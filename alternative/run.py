"""Second check of the non-SAT classes, including a complete catalogue crosswalk."""
import argparse
from array import array
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess as sp
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
N = 2_950_247
ORIGINAL = "35ce7b72bb24dd43ded9e8cbb3c7a0f9d367244db390ac7ed8bf57e42723bfde"
EXPECTED = {
    "mass.txt": "92efeddc439d375a3ce33c98c20805719e8f9163dc5f0158833b89ed0e334607",
    "hints.txt": "bebd7ebb2f7ad1f684e84c750b2f2d6a716c97051e88958968cf2a338b22bdcd",
    "cat10.bin": "095538894e580c40009d8540d8199b5a053730ecabe5f7f55b360b8f7fc61c81",
    "index.bin": "51ae943fb973b96533cd91fba86e711173621bdd7ba45cb6af5ab0facdda81b5",
    "level10.txt": ORIGINAL,
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def validate(path):
    d = digest(path)
    require(d == EXPECTED[path.name], path.name + " digest")
    print(path.name, d, flush=True)


def run(w, cmd):
    return sp.run(cmd, check=True, cwd=w, text=True, stdout=sp.PIPE).stdout


def compile_programs(w):
    for name in ("gen", "crosswalk", "elim", "check"):
        run(w, ["cc", "-std=gnu11", "-O3", HERE / (name + ".c"), "-o", w / name])


def catalogue(w, jobs):
    validate(BASE / "mass.txt")
    validate(BASE / "hints.txt")
    table = {}
    for line in (BASE / "mass.txt").read_text().splitlines():
        if re.fullmatch(r"\d+ \d+ \d+ \d+", line):
            r, n, count, _ = map(int, line.split())
            table[r, n] = count
    require(len(table) == 63, "reference histogram")
    log = run(w, ["./gen", str(min(3, jobs)), "cat10.bin"])
    counts = {(1, 3): 1}
    totals = {}
    for line in log.splitlines():
        r, count = map(int, re.match(r"rows (\d+): (\d+) classes", line).groups())
        totals[r] = count
        for n, value in re.findall(r" (\d+):(\d+)", line):
            counts[r, int(n)] = int(value)
    require(counts == table and totals == {
        r: sum(v for (i, _), v in table.items() if i == r) for r in range(1, 11)
    }, "support counts")
    print("All 62 nontrivial support counts and the initial row agree. Order ten:", totals[10], flush=True)
    cat = w / "cat10.bin"
    validate(cat)
    test = run(w, ["./gen", "T", "cat10.bin", "20000"])
    require("20000 relabelled samples, 0 code mismatches" in test, "canonical labels")
    print(test.strip(), flush=True)
    run(w, ["./crosswalk", "cat10.bin"])
    validate(w / "level10.txt")
    validate(w / "index.bin")
    return read_mapping(w)


def read_mapping(w):
    mapping = array("I")
    with (w / "index.bin").open("rb") as f:
        mapping.fromfile(f, N)
        require(not f.read(1), "trailing index")
    seen = bytearray(N)
    wanted = {}
    for line in (BASE / "hints.txt").read_text().splitlines():
        i, n, _ = map(int, line.split())
        require(0 <= i < N and i not in wanted, "repeated hint")
        wanted[i] = n
    require(len(wanted) == 12088, "hint count")
    cat = (w / "cat10.bin").read_bytes()
    hints = set()
    for j, i in enumerate(mapping):
        if i >= N or seen[i]:
            raise ValueError("not a permutation")
        seen[i] = 1
        if i in wanted:
            require(cat[41*j] == wanted[i], "hint support")
            hints.add(j)
    require(len(hints) == len(wanted), "lost index")
    print("Bijection checked. All 12088 hinted indices and supports match.", flush=True)
    return mapping, hints


def negative(w):
    # The catalog has passed its digest check. Only mutate tiny witness records.
    raw = (w / "cat10.bin").read_bytes()
    i = next(i for i in range(N) if raw[41*i] <= 10)
    j = next(j for j in range(N) if raw[41*j] >= 11)
    def rec(index, data):
        return struct.pack("<II", index, len(data)) + data
    valid = rec(i, b"K")
    f = w / "control.bin"
    f.write_bytes(valid)
    run(w, ["./check", "cat10.bin", f])
    require((w / "accepted.bin").read_bytes()[i] == 1, "positive control")
    tests = [valid[:-1], valid + valid, valid + b"\x00", rec(j, b"K"), rec(i, b"K?"),
             rec(N, b"K"), rec(j, b"o2B\x01"), rec(j, b"2C\x15"), rec(j, b"c0X")]
    for data in tests:
        f.write_bytes(data)
        result = sp.run(["./check", "cat10.bin", f], cwd=w, capture_output=True)
        require(result.returncode in (1, 2), "malformed certificate accepted or crash")
    print("One good record and nine negative controls passed.", flush=True)

def replay(w, folder, witness, indices):
    runlog = run(folder, [w / "check", w / "cat10.bin", witness])
    ledger = (folder / "accepted.bin").read_bytes()
    require(len(ledger) == N and max(ledger) <= 1, "ledger")
    rec, verified, un = map(int, re.search(
        r"records (\d+) verified (\d+) \([^)]+\) unresolved (\d+) FAILED 0 malformed 0;",
        runlog).groups())
    require(rec == len(indices) == verified + un and sum(ledger) == verified,
            "incomplete record count")
    holes = [i for i in indices if not ledger[i]]
    require(len(holes) == un, "acceptance outside shard")
    return holes


def stage(w, name, active, width, budget, jobs, archive=None, reuse=None):
    folder = w / name
    folder.mkdir()
    if active is not None:
        require(active and active == sorted(set(active)), "active indices")
        (folder / "input.txt").write_text("".join(str(i)+"\n" for i in active))
    def part(s):
        indices = range(s, N, width) if active is None else [i for i in active if i % width == s]
        if not indices:
            return []
        shard = folder / str(s)
        shard.mkdir()
        witness = shard / "proof.bin"
        cmd = [w / "elim", w / "cat10.bin", str(s), str(N), str(width), str(budget), witness]
        if active is not None:
            cmd.append(folder / "input.txt")
        filename = f"{name}-{s}.bin"
        if reuse:
            witness = reuse / filename
            require(witness.is_file() and not witness.is_symlink() and
                    0 < witness.stat().st_size <= 96*1024*1024, "unexpected artifact")
        else:
            with (shard / "search.log").open("wb") as out:
                sp.run(cmd, cwd=shard, stdout=out, stderr=sp.STDOUT, check=True)
        holes = replay(w, shard, witness, indices)
        if archive:
            shutil.copyfile(witness, archive / filename)
        print(name, s, "of", width, len(indices), "records, left", len(holes),
              "sha256", digest(witness), flush=True)
        return holes
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return sorted(i for part_result in pool.map(part, range(width)) for i in part_result)


def complete(w, jobs, mapping, hints, extra=False, archive=None, reuse=None):
    first = stage(w, "quick", None, 5, 20, jobs, archive, reuse)
    other = [i for i in first if i not in hints]
    print("Rank-free exclusions", N-len(first), "open", len(first),
          "of which non-hinted", len(other), flush=True)
    if other:
        other = stage(w, "cross", other, 5, 4000, jobs, archive, reuse)
    if other:
        other = stage(w, "deep", other, 3, 1000000, jobs, archive, reuse)
    require(not other, "non-hinted class missed " + str(other[:10]))
    # All classes outside hints now have accepted trees. Hints already
    # discharged by the rank-free stage can be removed from the residual.
    residual = [i for i in first if i in hints]
    if archive:
        lines = [digest(f) + '  ' + f.name for f in sorted(archive.glob('*.bin'))]
        (archive / 'SHA256SUMS').write_text(''.join(line + '\n' for line in lines))
    if extra:
        for limit in (15000, 100000):
            if residual:
                residual = stage(w, "extra"+str(limit), residual, 5, limit, jobs)
    require(set(residual) <= hints, "indices outside the public LRAT list")
    ids = sorted(mapping[i] for i in residual)
    data = "".join(str(i)+"\n" for i in ids).encode("ascii")
    if archive:
        (archive / "residual.txt").write_bytes(data)
    print("Non-hinted classes covered by the second checker:", N-len(hints))
    print("Total distinct classes with accepted trees:", N-len(ids))
    print("Remaining original SAT indices:", len(ids), "sha256", sha256(data).hexdigest())
    print("Classes outside the union of checked trees and the original SAT list: 0")
    print("The external SAT list is an interface, not a proof of its entries.")
    print("External graph assumptions and the link to Lean are separate.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3, choices=range(1, 6))
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--catalog-only", action="store_true")
    group.add_argument("--extra", action="store_true")
    group.add_argument("--save", action="store_true", help="write evidence/ in the working directory")
    group.add_argument("--replay", action="store_true", help="read evidence/ from a trusted run")
    args = parser.parse_args()
    require(sys.byteorder == "little" and array("I").itemsize == 4, "format")
    with tempfile.TemporaryDirectory(prefix="second-ten-") as tmp:
        w = Path(tmp).resolve()
        compile_programs(w)
        mapping, hints = catalogue(w, args.jobs)
        negative(w)
        if args.catalog_only:
            print("Catalogue and controls only. Trees not checked.")
        else:
            archive = Path.cwd() / "evidence" if args.save else None
            reuse = Path.cwd() / "evidence" if args.replay else None
            if archive:
                archive.mkdir()
            complete(w, args.jobs, mapping, hints, args.extra, archive, reuse)


if __name__ == "__main__":
    main()

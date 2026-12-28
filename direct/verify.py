"""Verify direct ten-row refutations, including the exact set of case IDs."""
import argparse
from collections import Counter
import concurrent.futures as cf
from functools import reduce
from hashlib import sha256
import operator
import os
from pathlib import Path
import shlex
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0, str(BASE / "ci"))
from triples import CATALOG, SIZE, build, hints, require, sha
from double import cake, controls

INPUT = "bd9832c5b459d19fdd87b0f8585d648214d1fdbe8820679e118de0f0f22c0d51"
LEDGER = "5968059d0d7cf2d8b6ba9bf665d432d744d9d597baf94cbacc8444e18de5e8a8"
FOUR = {35593, 103730, 103887, 118409, 118410, 118878, 162324, 183917,
        185186, 190782, 190783, 190824, 201736, 249299, 251026, 251041,
        251522, 2245206, 2249097}
HINTS = hints()
require(sha(BASE / "hints.txt") ==
        "bebd7ebb2f7ad1f684e84c750b2f2d6a716c97051e88958968cf2a338b22bdcd", "case list")
require(FOUR <= HINTS.keys(), "depth-four list")


def extract(level, output):
    require(sha(level) == CATALOG, "catalogue")
    with level.open("rb") as f, output.open("xb") as w:
        for i, line in enumerate(f):
            if i in HINTS:
                w.write(str(i).encode("ascii") + b" " + line)
    require(i + 1 == SIZE and sha(output) == INPUT, "selection")
    print("Selected exactly 12088 rows from", SIZE, "sha256", INPUT)


def read_rows(path):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == INPUT, "input")
    rows = {}
    for line in raw.splitlines():
        key, masks = line.split(b" ", 1)
        ix = int(key)
        a = list(map(int, masks.split()))
        require(ix in HINTS and ix not in rows and len(a) == 10, "index")
        require(all(0 < x < 65536 and bin(x).count("1") == 3 for x in a), "triple")
        require(reduce(operator.or_, a) == (1 << HINTS[ix][0]) - 1, "support")
        require(all(bin(x & y).count("1") <= 1 for j, x in enumerate(a)
                    for y in a[:j]), "packing")
        rows[ix] = masks + b"\n"
    require(rows.keys() == HINTS.keys(), "coverage")
    return rows


def compile_direct(tmp):
    flags = shlex.split(os.environ.get("CXXFLAGS", "-O3"))
    if sys.platform == "darwin" and "CXXFLAGS" not in os.environ:
        sdk = sp.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
        flags += ["-isystem", str(Path(sdk) / "usr/include/c++/v1")]
    exe = tmp / "direct"
    sp.run([os.environ.get("CXX", "c++"), "-std=c++20", *flags, "-UNDEBUG",
            "-I", BASE / "alternative", HERE / "direct.cpp", "-o", exe], check=True)
    return exe


def depth(i):
    return 4 if i in FOUR else 3


def check(args, w, rows):
    exe, rup = compile_direct(w), build(w, "rup")
    solver = os.environ.get("CADICAL") or shutil.which("cadical")
    require(solver, "CaDiCaL missing")
    print("CaDiCaL", sp.check_output([solver, "--version"], text=True).strip(), flush=True)
    if args.cake:
        controls(args.cake, w)
    require(0 <= args.part < args.parts <= 64, "invalid shard")
    todo = sorted(rows)[args.part::args.parts]
    if args.case is not None:
        require(args.case in todo, "case not in this shard")
        todo = [args.case]

    def verify(i):
        d = depth(i)
        with tempfile.TemporaryDirectory(dir=w) as folder:
            f, p = (Path(folder) / name for name in ("in.cnf", "out.lrat"))
            with f.open("wb") as out:
                sp.run([exe, str(d)], input=rows[i], stdout=out, check=True, timeout=180)
            with f.open("rb") as inp:
                header, fmt, v, c = inp.readline().split()
            require((header, fmt) == (b"p", b"cnf"), "header")
            r = sp.run([solver, "-q", "--lrat", "--no-binary", f, p],
                       stdout=sp.DEVNULL, timeout=900)
            require(r.returncode == 20, f"not UNSAT {i}")
            msg = sp.check_output([rup, f, p], text=True, timeout=300).split()
            require(msg[0] == "verified" and int(msg[1]) > 0, f"RUP {i}")
            if args.cake:
                require(cake(args.cake, f, p), f"cake_lpr {i}")
            return i, d, int(v), int(c), sha(f), int(msg[1]), sha(p), int(bool(args.cake))

    args.out.mkdir(exist_ok=True, parents=True)
    filename = f"case-{args.case}.txt" if args.case is not None else f"direct-{args.part}.txt"
    with (args.out / filename).open("x") as f, cf.ThreadPoolExecutor(args.jobs) as pool:
        for n, data in enumerate(pool.map(verify, todo), 1):
            print(*data, file=f)
            if args.case is not None:
                print(*data)
            if n % 250 == 0 or n == len(todo):
                f.flush()
                print(args.part, n, "/", len(todo), "checked", flush=True)


def merge(path, parts, dual):
    require(1 <= parts <= 64, "shards")
    lines, steps = {}, 0
    require(set(path.glob("direct-*.txt")) ==
            {path / f"direct-{j}.txt" for j in range(parts)}, "shard files")
    for j in range(parts):
        rows = (path / f"direct-{j}.txt").read_text().splitlines()
        expected = sorted(HINTS)[j::parts]
        require(len(rows) == len(expected), "shard size")
        for i, text in zip(expected, rows):
            ix, d, v, c, cnf, n, trace, checked = text.split()
            require(int(ix) == i and int(d) == depth(i) and i not in lines, "identity")
            require(int(n) > 0 and checked in ("0", "1") and
                    (not dual or checked == "1"), "checkers")
            require(len(trace) == 64 and int(trace, 16) >= 0, "proof digest")
            steps += int(n)
            lines[i] = f"{i} {d} {v} {c} {cnf}\n"
    require(lines.keys() == HINTS.keys(), "missing case")
    digest = sha256("".join(lines[i] for i in sorted(lines)).encode("ascii")).hexdigest()
    require(digest == LEDGER, "formula ledger " + digest)
    print("Exact case set and ordered formula ledger matched:", digest)
    print("Support counts", sorted(Counter(HINTS[i][0] for i in lines).items()))
    print("Depth counts", sorted(Counter(depth(i) for i in lines).items()))
    print("Checked", len(lines), "direct refutations,", steps, "derived clauses.",
          "RUP + cake_lpr required." if dual else "RUP required.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--extract", type=Path, metavar="LEVEL10")
    mode.add_argument("--rows", type=Path)
    mode.add_argument("--merge", action="store_true")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--parts", type=int, default=1)
    p.add_argument("--part", type=int, default=0)
    p.add_argument("--jobs", type=int, default=1, choices=range(1, 7))
    p.add_argument("--case", type=int)
    p.add_argument("--cake", type=Path)
    p.add_argument("--dual", action="store_true", help="require both checkers at merge")
    opt = p.parse_args()
    if opt.extract:
        extract(opt.extract, opt.out)
    elif opt.merge:
        merge(opt.out, opt.parts, opt.dual)
    else:
        require(not opt.dual or opt.cake, "use --cake for dual checking")
        with tempfile.TemporaryDirectory() as tmp:
            check(opt, Path(tmp), read_rows(opt.rows))

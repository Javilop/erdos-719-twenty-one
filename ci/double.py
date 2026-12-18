#!/usr/bin/env python3
"""Replay each LRAT proof twice, with the local RUP code and upstream cake_lpr."""
import argparse
import concurrent.futures as cf
import hashlib
from pathlib import Path
import os
import shutil
import subprocess as sp
import tempfile
import time

from triples import CATALOG, JOBS, SIZE, build, hints, require, sha

# SHA-256 of lines sorted by numeric index, each with a newline and the five
# fields index, profile, variables, clauses, formula SHA-256, space-separated.
# Computed from the eight SAT ledgers in public run 50224725333.
ORIGINAL = "378610f2c96de6adf5dabd80fa17be38e3135b846580f0e0159d5ebf94b02bd0"


def cake(executable, formula, proof):
    r = sp.run([executable, formula, proof], text=True, capture_output=True, timeout=360)
    # The checker can exit normally on a bad proof. Check the actual verdict.
    return (r.returncode == 0 and r.stdout.strip() == "s VERIFIED UNSAT"
            and not r.stderr.strip())


def controls(executable, work):
    with tempfile.TemporaryDirectory(dir=work) as folder:
        f, p = (Path(folder) / name for name in ("unit.cnf", "unit.lrat"))
        # (x), (not x or y), (not y)
        f.write_text("p cnf 2 3\n1 0\n-1 2 0\n-2 0\n")
        proof = "4 0 1 2 3 0\n"
        p.write_text(proof)
        require(cake(executable, f, p), "valid LRAT control rejected")
        for bad in ("", "4 0 1 2 0\n", "4 0 1 2 7 0\n"):
            p.write_text(bad)
            require(not cake(executable, f, p), "bad LRAT control accepted")
        p.write_text(proof)
        f.write_text("p cnf 2 3\n1 0\n-1 2 0\n2 0\n")
        require(not cake(executable, f, p), "satisfiable formula accepted")
    print("cake_lpr accepted the valid derivation and rejected four controls.", flush=True)


def inputs(work, part, parts):
    path = work / "level10.txt"
    require(sha(path) == CATALOG, "catalogue hash")
    jobs = []
    todo = {ix: item for ix, item in hints().items() if ix % parts == part}
    with path.open() as f:
        for i, row in enumerate(f):
            if i in todo:
                order, profile = todo.pop(i)
                vals = list(map(int, row.split()))
                require(len(vals) == 10 and max(vals).bit_length() == order, "bad support")
                jobs.append((profile, i, row))
    require(i + 1 == SIZE and not todo and jobs, "missing catalogue row")
    return sorted(jobs, reverse=True)


def replay(work, out, checker, part, parts):
    controls(checker, work)
    todo = inputs(work, part, parts)
    solver = os.environ.get("CADICAL") or shutil.which("cadical")
    require(solver, "cadical required")
    print("CaDiCaL", sp.check_output([solver, "--version"], text=True).strip())
    cnf, rup = build(work, "cnf"), build(work, "rup")

    def run(job):
        profile, i, row = job
        with tempfile.TemporaryDirectory(dir=work) as temp:
            path = Path(temp)
            f = path / "in"
            f.write_text(f"{i} {row}")
            reply = sp.check_output([cnf, str(profile), f, path], text=True)
            index, variables, clauses = map(int, reply.split())
            require(index == i and variables > 0 and clauses > 0, f"CNF {i}")
            q, trace = path / f"{i}.cnf", path / "proof.lrat"
            r = sp.run([solver, "-q", "--lrat", "--no-binary", q, trace],
                       stdout=sp.DEVNULL, timeout=900)
            require(r.returncode == 20, f"solver {i}")
            msg = sp.check_output([rup, q, trace], text=True)
            require(msg.startswith("verified ") and int(msg.split()[1]) > 0, f"RUP {i}")
            require(cake(checker, q, trace), f"cake_lpr rejected {i}")
            return i, profile, variables, clauses, sha(q), int(msg.split()[1]), sha(trace)

    start = time.monotonic()
    with (out / f"double-{part}.txt").open("w") as f, cf.ThreadPoolExecutor(JOBS) as pool:
        for n, data in enumerate(pool.map(run, todo), 1):
            print(*data, file=f)
            if n % 100 == 0 or n == len(todo):
                f.flush()
                print(part, n, "/", len(todo), "RUP + cake_lpr",
                      round(time.monotonic()-start, 1), "s", flush=True)


def merge(out, parts):
    want = hints()
    lines = {}
    total = 0
    for part in range(parts):
        for row in (out / f"double-{part}.txt").read_text().splitlines():
            a, b, c, d, formula, e, proof = row.split()
            i, profile, variables, clauses, steps = map(int, (a, b, c, d, e))
            require(i % parts == part and i not in lines and i in want, "index")
            require(profile == want[i][1] and min(variables, clauses, steps) > 0, "data")
            require(len(bytes.fromhex(formula)) == len(bytes.fromhex(proof)) == 32, "digest")
            lines[i] = f"{i} {profile} {variables} {clauses} {formula}\n"
            total += steps
    require(set(lines) == set(want) and len(lines) == 12088, "incomplete coverage")
    digest = hashlib.sha256("".join(lines[i] for i in sorted(lines)).encode()).hexdigest()
    require(digest == ORIGINAL, "disagreement with original public formula ledger")
    print("PASS.", len(lines), "formulas matched the original run.", digest)
    print("RUP and cake_lpr accepted each LRAT file.", total, "derived clauses.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path, default=Path("work"))
    p.add_argument("--out", type=Path, default=Path("results"))
    p.add_argument("--checker", type=Path, default=Path("cake/cake_lpr"))
    p.add_argument("--parts", type=int, default=1)
    p.add_argument("--part", type=int, default=0)
    p.add_argument("--merge", action="store_true")
    args = p.parse_args()
    require(0 <= args.part < args.parts <= SIZE, "part")
    work, out = args.work.resolve(), args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    if args.merge:
        merge(out, args.parts)
    else:
        replay(work, out, args.checker.resolve(), args.part, args.parts)

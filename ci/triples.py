#!/usr/bin/env python3
"""Exhaustive ten-row check. Defaults to a full, fresh run in a temporary directory."""
import argparse
from collections import Counter
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess as sp
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
JOBS = int(os.getenv("JOBS", "4"))
CATALOG = "35ce7b72bb24dd43ded9e8cbb3c7a0f9d367244db390ac7ed8bf57e42723bfde"
SIZE = 2950247
BY_ORDER = [4, 328, 11291, 102338, 368144, 680217, 758705, 565313,
            300850, 118946, 35423, 7651, 1037]


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def build(folder, target):
    flags = shlex.split(os.environ.get("CXXFLAGS", "-O3"))
    if sys.platform == "darwin" and "CXXFLAGS" not in os.environ:
        sdk = sp.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
        flags += ["-isystem", str(Path(sdk) / "usr/include/c++/v1")]
    exe = folder / target
    sp.run([*shlex.split(os.getenv("CXX", "c++")), "-std=c++20", "-pthread", *flags,
            ROOT / "src" / (target+".cpp"), "-o", exe], check=True)
    return exe


def catalog(work):
    sp.run([build(work, "catalog"), str(JOBS)], cwd=work, check=True)
    out = sp.check_output([build(work, "mass"), str(JOBS)], cwd=work)
    require(out == (ROOT / "mass.txt").read_bytes(), "labelled mass check changed")
    require(sha(work / "level10.txt") == CATALOG, "catalogue hash mismatch")
    print("All labelled masses agree.", CATALOG, flush=True)


def hints():
    result = {}
    for line in (ROOT / "hints.txt").read_text().splitlines():
        ix, n, profile = map(int, line.split())
        require(0 <= ix < SIZE and ix not in result and 4 <= profile <= 8, line)
        result[ix] = (n, profile)
    require(len(result) == 12088, "hint count")
    return result


def selection(work, part, parts):
    """Match every preprocessor decision to exactly one regenerated input row."""
    hint = hints()
    count = Counter()
    todo = []
    with (work / "pre.txt").open() as ledger, (work / "level10.txt").open() as entries:
        for ix, row in enumerate(entries):
            if ix % parts != part:
                continue
            j, n, stage, visits = map(int, next(ledger).split())
            require(j == ix and stage in (0,1,2,3) and visits >= 0, "preprocessor record")
            a = row.split()
            require(len(a)==10 and n == max(map(int,a)).bit_length(), "support mismatch")
            require((n <= 10) == (stage == 1) and 9 <= n <= 21, "balanced cut")
            require((stage == 0) == (ix in hint), f"unexpected status {ix}")
            count[n,stage] += 1
            if stage == 0:
                order, profile = hint[ix]
                require(order == n, "hint order")
                todo.append((profile, ix, row))
        require(ix+1==SIZE and not ledger.read(), "catalogue or ledger length")
    return count, sorted(todo, reverse=True)


def sat_jobs(work, todo, out, part):
    exe, check = build(work, "cnf"), build(work, "rup")
    solver = os.environ.get("CADICAL") or shutil.which("cadical")
    require(solver, "cadical required")
    print("CaDiCaL", sp.check_output([solver, "--version"], text=True).strip(), flush=True)
    def run(job):
        profile, ix, row = job
        with tempfile.TemporaryDirectory(dir=work) as temp:
            path = Path(temp)
            f = path / "in"
            f.write_text(f"{ix} {row}")
            reply = sp.check_output([exe, str(profile), f, path], text=True)
            j, variables, clauses = map(int, reply.split())
            require(ix==j and variables>0 and clauses>1, f"formula {ix}")
            q, trace = path / f"{ix}.cnf", path / "proof.lrat"
            r = sp.run([solver, "-q", "--lrat", "--no-binary", q, trace], stdout=sp.DEVNULL)
            require(r.returncode == 20, f"not UNSAT at {ix}")
            msg = sp.check_output([check, q, trace], text=True)
            require(msg.startswith("verified ") and int(msg.split()[1]) > 0, f"RUP {ix}")
            return ix, profile, variables, clauses, sha(q), int(msg.split()[1])

    # The proof is consumed immediately. Disk use scales with the worker
    # count. Only the audit ledger is retained.
    steps = 0
    start = time.monotonic()
    with out.open("w") as w, cf.ThreadPoolExecutor(max_workers=JOBS) as pool:
        for number, line in enumerate(pool.map(run, todo), 1):
            print(*line, file=w)
            steps += line[-1]
            if number % 250 == 0 or number == len(todo):
                w.flush()
                print(part, "checked", number, "of", len(todo),
                      "in", round(time.monotonic()-start,1), "s", flush=True)
    return steps


def shard(work, out, part, parts, prepared=False):
    require(sha(work / "level10.txt")==CATALOG, "input catalogue changed")
    if not prepared:
        sp.run([build(work, "search"), str(JOBS), str(part), str(parts),
                work / "level10.txt", work / "pre.txt"], check=True)
    counts, todo = selection(work, part, parts)
    output = out / f"sat-{part}.txt"
    steps = sat_jobs(work, todo, output, part)
    report = dict(catalog=CATALOG, part=part, parts=parts, sha=sha(output),
                  pre=sha(work/"pre.txt"), steps=steps,
                  counts=[[n,stage,k] for (n,stage),k in sorted(counts.items())])
    (out / f"report-{part}.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Success", part, "out of", parts, "RUP steps", steps, flush=True)


def merge(out, parts):
    hint = hints()
    total, seen, by_profile = Counter(), set(), Counter()
    for part in range(parts):
        r = json.loads((out / f"report-{part}.json").read_text())
        log = out / f"sat-{part}.txt"
        require([r["part"],r["parts"],r["catalog"],r["sha"]] ==
                [part,parts,CATALOG,sha(log)], "shard identity")
        counts = Counter()
        for n,stage,k in r["counts"]:
            require(9<=n<=21 and stage in (0,1,2,3) and k>0, "bad count")
            total[n,stage] += k
            counts[n,stage] += k
        require(sum(counts.values())==len(range(part,SIZE,parts)), "shard size")
        local = Counter()
        steps = 0
        for line in log.read_text().splitlines():
            a,b,c,d,digest,e = line.split()
            ix, profile, v, clauses, length = map(int,(a,b,c,d,e))
            n, expected = hint[ix]
            require(ix%parts==part and ix not in seen and expected==profile, "misplaced formula")
            require(v>0 and clauses>0 and length>0 and len(bytes.fromhex(digest))==32, "bad formula")
            local[n] += 1
            seen.add(ix)
            steps += length
            by_profile[profile] += 1
        require(steps == r["steps"], "RUP sum")
        require(all(counts[n,0]==local[n] for n in range(9,22)), "unaccounted formula")
    require(seen == set(hint), "incomplete SAT coverage")
    print("order    total     cut   depth2   depth3    RUP")
    for n, size in enumerate(BY_ORDER,9):
        counts = [total[n,j] for j in (1,2,3,0)]
        require(sum(counts)==size, f"total at {n}")
        print(f"{n:5}{size:9}"+"".join(f"{z:8}" for z in counts))
    require(sum(total.values())==SIZE, "grand total")
    print("Formula profiles", sorted(by_profile.items()))
    print("Verified", SIZE, "connected classes including", len(seen), "checked UNSAT traces.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--step", choices=["all","catalog","shard","merge"],default="all")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--part",type=int,default=0)
    parser.add_argument("--parts",type=int,default=1)
    args = parser.parse_args()
    require(0<=args.part<args.parts<=128 and 1<=JOBS<=24,"bad shard or worker count")
    require(args.step=="all" or (args.work and args.out),"provide --work and --out for split runs")
    require(args.step!="all" or args.parts==1, "full run uses a single shard")
    with tempfile.TemporaryDirectory() as tmp:
        work = (args.work or Path(tmp)).resolve()
        out = (args.out or Path(tmp)).resolve()
        work.mkdir(parents=True,exist_ok=True)
        out.mkdir(parents=True,exist_ok=True)
        if args.step in ("all","catalog"):
            catalog(work)
        if args.step in ("all","shard"):
            shard(work, out, args.part, args.parts)
        if args.step in ("all","merge"):
            merge(out,args.parts)


if __name__=="__main__":
    main()

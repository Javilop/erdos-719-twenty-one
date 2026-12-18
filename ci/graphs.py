#!/usr/bin/env python3
"""Regenerate the graph lists and check the matching and cut witnesses."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile
from triples import JOBS, build, require

# q, k, upper edge count, number of unlabelled graphs in the input.
TABLE = [(7,1,17,141), (8,1,23,2570), (9,1,20,39667),
         (10,1,22,1073736), (11,1,22,5393580),
         (8,2,16,5137), (9,2,18,87063)]
CUTS = [(13,23,116688), (11,25,12533)]


def main():
    geng = os.getenv("GENG") or shutil.which("nauty-geng") or shutil.which("geng")
    require(geng, "nauty geng required")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        graphs, cuts = build(work,"graphs"), build(work,"cuts")

        def pipe(options, exe, args):
            with sp.Popen([geng,"-q",*options], stdout=sp.PIPE) as p:
                r = sp.check_output([exe,*map(str,args)], stdin=p.stdout)
                p.stdout.close()
                require(p.wait()==0, "graph generation failed")
            return list(map(int,r.split()))

        def links(row):
            q,k,h,total = row
            options = ["-d3" if k==1 else "-d2", str(q), f"0:{h}"]
            a,b,n,v = pipe(options,graphs,(q,k,h))
            require((a,b,n)==(q,k,total) and 0<v<=n, f"link enumeration {row}")
            if k==2 or q not in (9,10):
                require(v==n, f"missing witnesses {row}")
            return f"q={q} k={k} graphs={n} excluded={v}"

        def split(row):
            edges,limit,total=row
            ans=pipe(["-D6","12",f"{edges}:{edges}"],cuts,(edges,limit))
            require(ans==[12,edges,limit,total],f"cut enumeration {row}")
            return f"12 vertices, {edges} absent pairs, {total} cuts below {limit}"

        with ThreadPoolExecutor(max_workers=min(5,JOBS)) as pool:
            for answer in pool.map(links,TABLE):
                print(answer,flush=True)
            for answer in pool.map(split,CUTS):
                print(answer,flush=True)
        print("All link and shadow checks passed.")


if __name__=="__main__":
    main()

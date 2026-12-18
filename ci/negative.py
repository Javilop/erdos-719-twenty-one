#!/usr/bin/env python3
"""Positive and negative controls. All edits are confined to temporary copies."""
from pathlib import Path
import subprocess as sp
import tempfile
import resource
from triples import build, require


def main():
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        def run(exe,args=(),input="",positive=True):
            r=sp.run([exe,*map(str,args)], cwd=work, input=input,text=True,
                     stdout=sp.PIPE, stderr=sp.PIPE)
            require((r.returncode==0)==positive, f"unexpected outcome on {exe} {args}")

        rup=build(work,"rup")
        q,t=work/"in.cnf",work/"proof.lrat"
        valid="p cnf 2 3\n1 0\n-1 2 0\n-2 0\n"
        trace="4 0 1 2 3 0\n"
        q.write_text(valid)
        t.write_text(trace)
        run(rup,(q,t))
        for bad in ["","4 0 1 2 0\n","4 0 -1 2 3 0\n","4 0 1 2 5 0\n",
                    "3 0 1 2 3 0\n","4 3 0 1 2 3 0\n","4 0 1 2 3\n"]:
            t.write_text(bad)
            run(rup,(q,t),positive=False)
        t.write_text(trace)
        for bad in [valid.replace("-2 0","2 0"), valid.replace("2 3","2 4"),valid+"1 0\n"]:
            q.write_text(bad)
            run(rup,(q,t),positive=False)
        print("RUP accepted the valid derivation and rejected ten edits.")

        checker=build(work,"mass")
        # A connected two-row packing has one class. The mass check at
        # this stage must reject an incomplete or repeated list.
        path=work/"level2.txt"
        for bad in ["", "7 25\n7 25\n", "7 11\n", "7 56\n", "7 25 0\n"]:
            path.write_text(bad)
            r=sp.run([checker,"1"], cwd=work, capture_output=True,text=True)
            require(r.returncode!=0 and "2 rows:" not in r.stdout,"bad list accepted")
        path.write_text("7 25\n")
        r=sp.run([checker,"1"], cwd=work, capture_output=True,text=True)
        require(r.returncode!=0 and "2 rows: 1 distinct classes" in r.stdout
                and "3 rows:" not in r.stdout,"incorrect truncation check")
        print("Two-row list accepted. Five corruptions and a truncated catalogue rejected.")

        # A real assertion-enabled build must reject a truncated witness stream.
        graph=build(work,"graphs")
        run(graph,(7,1,17),input="not-graph6\n",positive=False)
        run(graph,(7,1,17),positive=False)
        print("Graph reader rejected an invalid graph and an empty stream.")


if __name__=="__main__":
    main()

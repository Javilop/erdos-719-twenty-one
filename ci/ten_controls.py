#!/usr/bin/env python3
"""Check all Ten* axiom reports and require type mismatches at changed theorem applications.

Run after building TenDependencies.lean and TenAudit.lean in the Lean environment.
Accept a directory argument containing these two files and a second one with the axiom log.
"""
from pathlib import Path
import json
import re
import subprocess as sp
import sys
import tempfile

directory = Path(sys.argv[1]).resolve()
report = Path(sys.argv[2]).read_text()
material = [(directory / ("Ten" + f + ".lean")).read_text() for f in ("Dependencies", "Audit")]
source = material[1]
names = ["Sauer.Links.Ten." + n for txt in material for n in re.findall(r"^theorem ([\w.]+)", txt, re.M)]
found = re.findall(r"'(Sauer\.Links\.Ten\.[^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
if names != [n for n, _ in found]:
    raise SystemExit("Axiom reports incomplete")
for name, row in found:
    if set(filter(None, re.split(r",\s*", row))) - {"Classical.choice", "propext", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom in {name}")
print("All", len(names), "axiom reports passed")

cases = []
for field in ("nine : NineCheck","del : DeletionCheck","cut : CutGraphCheck","k1 : K1Table","search : FinalSearch"):
    for name in ("deletion_check","deletion_through_ten","explicit_inputs"):
        cases.append((name,field,field.split(":")[0]+": True"))
for field in ("graph : LinkGraphCheck","extra : GraphEightNine","shadow12 : ShadowTwelve"):
    cases.append(("explicit_inputs",field,field.split(":")[0]+": True"))
for field in ("k1 : K1Witnesses","k2 : K2Witnesses","cuts : CutWitnesses"):
    cases.append(("witness_inputs",field,field.split(":")[0]+": True"))
cases.extend([
    ("deletion_through_ten","Limited 10","Limited 11"),
    ("deletion_through_ten","2*nup A","1*nup A"),
    ("deletion_through_ten","(A \\ P)","A"),
    ("deletion_through_ten","Uniform 3","Uniform 4"),
    ("covering","Limited 21","Limited 22"),
    ("covering","Paid r A","Paid (r-1) A"),
    ("local_decomposition","Mixed r 21 11","Mixed r 21 12"),
    ("decomposition","M.card ≤ 21","M.card ≤ 22"),
    ("decomposition","D.card ≤","D.card <"),
    ("link_k1","= 9","= 8"),
    ("link_k1","= 3","= 4"),
    ("link_k1","StableAt 10","StableAt 11"),
    ("link_k1","21 ≤","22 ≤"),
    ("degree_k1","StableAt 10","StableAt 11"),
    ("degree_k1","Minimum G 4","Minimum G 5"),
    ("exchange_limit","(pts L).card","(pts L).card + 1"),
    ("shadow_limit","51 ≤","52 ≤"),
    ("shadow_limit","48 ≤","49 ≤"),
    ("checked_instance","nup B = 10","nup B = 11"),
])

def run(negative, folder):
    header = source.split("theorem ", 1)[0]
    line_to_case = {}
    txt = header
    for i, (name, old, new) in enumerate(cases):
        statement = source.split("theorem " + name + " ",1)[1].split("\n\n",1)[0]
        if statement.count(old) != 1:
            raise SystemExit(f"Target is ambiguous for {name}: {old}")
        sig, body = statement.split(":= by\n",1)
        if old not in sig:
            raise SystemExit("Attempt to mutate a proof")
        if negative:
            sig = sig.replace(old,new)
        txt += f"theorem test_{i} " + sig + ":= by\n"
        start = txt.count("\n")+1
        txt += body+"\n\n"
        for k in range(start, start+1+body.count("\n")):
            line_to_case[k]=i
    path = folder / ("Changed.lean" if negative else "Unchanged.lean")
    path.write_text(txt + "end Sauer.Links.Ten\n")
    p=sp.run(["lean","-j1","-s65536","-DwarningAsError=true","-DmaxErrors=100","--json",str(path)],
        text=True,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=600)
    if not negative:
        if p.returncode:
            raise SystemExit(p.stdout)
        print("Accepted",len(cases),"unchanged controls")
        return
    rows=[json.loads(line) for line in p.stdout.splitlines() if line.strip()]
    indices=set()
    for msg in rows:
        k=msg["pos"]["line"]
        if k not in line_to_case or msg["severity"]!="error" or "type mismatch" not in msg["data"].lower():
            raise SystemExit(f"Unexpected error at line {k} in case {line_to_case.get(k)}: {msg['data']}")
        indices.add(line_to_case[k])
    if p.returncode!=1 or indices!=set(range(len(cases))):
        raise SystemExit(f"Surviving mutations {[(i,cases[i]) for i in sorted(set(range(len(cases)))-indices)]}")
    for name, old, new in cases:
        print(f"Rejected in {name}: {old!r} changed to {new!r}")
    print("All",len(cases),"mutations rejected at unchanged proof lines")

with tempfile.TemporaryDirectory() as tmp:
    for mode in (False,True):
        run(mode,Path(tmp))

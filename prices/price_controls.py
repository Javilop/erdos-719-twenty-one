#!/usr/bin/env python3
"""Check all Price declarations and compare the conclusions with TenAudit.lean.
For each negative control only the statement changes. A type mismatch must
occur inside the unmodified proof.
"""
from pathlib import Path
import json
import re
import subprocess as sp
import sys
import tempfile

directory = Path(sys.argv[1]).resolve()
report = Path(sys.argv[2]).read_text()
material = [(directory / (f + ".lean")).read_text() for f in ("SharedPrices", "PriceAudit")]
source = material[1]
names = ["Sauer.Links.Price." + n for txt in material for n in re.findall(r"^theorem ([\w.]+)", txt, re.M)]
found = re.findall(r"'(Sauer\.Links\.Price\.[^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
if len(names) != 18 or names != [n for n, _ in found]:
    raise SystemExit("Axiom reports incomplete")
for name, row in found:
    if set(filter(None, re.split(r",\s*", row))) - {"Classical.choice", "propext", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom in {name}")
print("All", len(names), "axiom reports passed")


original=(directory/"TenAudit.lean").read_text()
for f in ("covering", "local_decomposition", "decomposition"):
    def conclusion(s):
        return s.split("theorem "+f+" ",1)[1].split(" :\n",1)[1].split(":= by",1)[0]
    if conclusion(source)!=conclusion(original):
        raise SystemExit("Conclusion changed in "+f)
print("All three conclusions match TenAudit verbatim")
cases=[]
for field in ("nine : NineCheck","del : DeletionCheck","cut : CutGraphCheck","k1 : Ten.K1Table","search : Ten.FinalSearch","sh : ShadowTwelve"):
    for name in ("covering","local_decomposition","decomposition"):
        cases.append((name,field,field.split(":")[0]+": True"))
cases.extend([
    ("covering","Limited 21","Limited 22"),
    ("covering","Paid r A","Paid (r-1) A"),
    ("local_decomposition","Mixed r 21 11","Mixed r 21 12"),
    ("decomposition","M.card ≤ 21","M.card ≤ 22"),
    ("decomposition","D.card ≤","D.card <"),
    ("score_test","167 ≤","168 ≤"),
    ("score_test","then 2","then 1"),
    ("score_test","70 ≤","71 ≤"),
    ("six_test","≤ 6","≤ 5"),
    ("six_test","= 13","= 14"),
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
    path.write_text(txt + "end Sauer.Links.Price\n")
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

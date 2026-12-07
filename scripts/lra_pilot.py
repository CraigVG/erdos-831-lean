"""Measure proof coverage in cvc5 Alethe output for ordered five-point systems.

Run with verification/six-seven on PYTHONPATH, cvc5 1.0.3 and Z3 4.8.12.
No solver output is accepted as a Lean proof by this script.
"""
from collections import Counter
from pathlib import Path
import argparse,json,re,subprocess,time
from angles import formula

p=argparse.ArgumentParser()
p.add_argument("rows",type=Path)
p.add_argument("output",type=Path)
args=p.parse_args()
rows=[json.loads(l) for l in args.rows.read_text().splitlines()]
bad=sorted((r for r in rows if r["result"]=="unsat"),key=lambda r:(r["word"],r["order"]))
args.output.mkdir(exist_ok=True)
for idx in [0,len(bad)//4,len(bad)//2,3*len(bad)//4,len(bad)-1]:
    r=bad[idx]; name=r["word"]+"-"+r["order"]
    query="(set-logic QF_LRA)\n"+formula(5,r["word"],r["order"]).to_smt2()+"\n(get-proof)\n"
    (args.output/(name+".smt2")).write_text(query)
    t=time.monotonic()
    proc=subprocess.run(["cvc5","--lang=smt2","--produce-proofs","--proof-format-mode=alethe",
        "--proof-granularity=dsl-rewrite","--tlimit=60000"],input=query,text=True,capture_output=True,timeout=90)
    s=proc.stdout
    (args.output/(name+".alethe")).write_text(s)
    print(json.dumps(dict(name=name,returncode=proc.returncode,status=s.splitlines()[:1],
        bytes=len(s.encode()),seconds=round(time.monotonic()-t,2),
        rules=Counter(re.findall(r":rule ([^\s)]+)",s)),stderr=proc.stderr[:350])),flush=True)

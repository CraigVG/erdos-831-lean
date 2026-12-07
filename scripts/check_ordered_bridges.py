"""Generate and kernel-check a set of archived geometric implications on a VM.

Run under 'lake env' with the archived angles.py and signs.py on PYTHONPATH.
Each successful row records a source checksum, wall time and memory use.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
from ordered_query_bridge import generate

def check(task):
    word, order, directory = task
    stem='C'+word+'_'+order
    source=directory/(stem+'.lean')
    generate(word,order,source)
    digest=hashlib.sha256(source.read_bytes()).hexdigest()
    log=source.with_suffix('.log')
    metrics=source.with_suffix('.time')
    started=time.monotonic()
    with log.open('w') as stream:
        result=subprocess.run(['/usr/bin/time','-f','%M','-o',str(metrics),
                               'lean',str(source)],stdout=stream,stderr=subprocess.STDOUT,timeout=240)
    text=log.read_text()
    name='Erdos831.RankedPlane.eliminate_'+word+'_'+order
    expected=f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    return dict(word=word,order=order,valid=result.returncode==0 and expected in text,
                seconds=round(time.monotonic()-started,2),rss_kib=int(metrics.read_text().splitlines()[-1]),
                source_sha256=digest)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('transcript',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--workers',type=int,default=12)
    args=parser.parse_args()
    rows=[json.loads(s) for s in args.transcript.read_text().splitlines()]
    keys=sorted((r['word'],r['order']) for r in rows if r['result']=='unsat')
    assert len(keys)==len(set(keys))==2330
    args.output.mkdir(parents=True,exist_ok=True)
    report=args.output/'checked.jsonl'
    done={ (r['word'],r['order']) for r in map(json.loads,report.read_text().splitlines()) if r['valid']} if report.exists() else set()
    os.environ['LEAN_NUM_THREADS']='1'
    failed=0
    with report.open('a') as receipt, ProcessPoolExecutor(args.workers) as pool:
        pending=[pool.submit(check,(*k,args.output)) for k in keys if k not in done]
        for job in as_completed(pending):
            row=job.result()
            receipt.write(json.dumps(row)+'\n');receipt.flush()
            if not row['valid']:
                failed+=1
                print('failed',row['word'],row['order'],flush=True)
                if failed>=3:
                    for other in pending:other.cancel()
                    break
    if failed:raise SystemExit('At least one checked implication failed')

if __name__=='__main__':main()

"""Replay the archived exclusions only after all geometry bridges pass.

Run on the VM in the pinned Lean-SMT Lake environment. The inputs are the
immutable transcript and the directory produced by check_ordered_bridges.py.
Retain a compiled proof for each real geometric exclusion, not just a verdict.
"""
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import argparse, hashlib, json, os, subprocess, time

def case_source(path,word,order,repair=False):
    source=path.read_text()
    typ=source.split('    (exclude : ',1)[1].split(') : False := by',1)[0]
    n=sum(order.index(c)*4**i for i,c in enumerate(word))
    imports='public import Smt\npublic import Smt.Real\npublic import Erdos831.RankWords\n'
    if repair:
        imports+='public import SixReplay.EqualitySum\n'
    enable='enableEqualitySumReconstruction\n' if repair else ''
    source=source.replace('public import Erdos831.FiveSignOrder',imports+'public import Erdos831.FiveSignOrder')
    source=source.replace('end Erdos831.RankedPlane',f'''
{enable}set_option maxHeartbeats 16000000 in
private theorem arithmetic : {typ} := by
  intros
  smt [*]

theorem excluded_{word}_{order} : Excluded {n} := by
  intro F h
  exact eliminate_{word}_{order} F '''+' '.join(f'(h {i})' for i in range(10))+f''' arithmetic

#print axioms excluded_{word}_{order}
end Erdos831.RankedPlane''')
    return source

def replay(task):
    word,order,origin,out,plugin,digest,timeout,repair=task
    stem='C'+word+'_'+order
    old=origin/(stem+'.lean')
    if hashlib.sha256(old.read_bytes()).hexdigest()!=digest:
        raise ValueError('Geometry bridge changed: '+stem)
    path=out/'SixReplay'/(stem+'.lean')
    path.write_text(case_source(old,word,order,repair))
    log=out/'logs'/(stem+'.log')
    metric=log.with_suffix('.rss')
    product=out/'.lake/build/lib/lean/SixReplay'/(stem+'.olean')
    cmd=['/usr/bin/time','-f','%M','-o',str(metric),'timeout','--kill-after=10',
         str(timeout),'lean','--root='+str(out),'--plugin='+str(plugin),'-o',str(product),str(path)]
    started=time.monotonic()
    with log.open('w') as stream:rc=subprocess.run(cmd,stdout=stream,stderr=subprocess.STDOUT).returncode
    axioms=f"'Erdos831.RankedPlane.excluded_{word}_{order}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    return dict(word=word,order=order,valid=rc==0 and axioms in log.read_text() and product.is_file(),
                returncode=rc,seconds=round(time.monotonic()-started,2),
                rss_kib=int(metric.read_text().splitlines()[-1]),source_sha256=hashlib.sha256(path.read_bytes()).hexdigest())

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('transcript','bridges','output','plugin'):p.add_argument(k,type=Path)
    p.add_argument('--workers',type=int,default=12)
    p.add_argument('--timeout',type=int,default=180)
    p.add_argument('--repair-failed',action='store_true',help='Retry previously rejected terms with the equality-sum proof rule')
    args=p.parse_args()
    origin=args.bridges.resolve();out=args.output.resolve()
    rows=[json.loads(s) for s in args.transcript.read_text().splitlines()]
    keys={(r['word'],r['order']) for r in rows if r['result']=='unsat'}
    valid={(r['word'],r['order']):r['source_sha256'] for r in map(json.loads,(origin/'checked.jsonl').read_text().splitlines()) if r['valid']}
    if keys!=set(valid) or len(keys)!=2330:raise SystemExit('Full geometric implication check is incomplete')
    for sub in ['SixReplay','logs','.lake/build/lib/lean/SixReplay']:(out/sub).mkdir(parents=True,exist_ok=True)
    receipt=out/'checked.jsonl'
    prior=list(map(json.loads,receipt.read_text().splitlines())) if receipt.exists() else []
    done={(r['word'],r['order']) for r in prior if r['valid']}
    todo=keys-done
    if args.repair_failed:
        todo &= {(r['word'],r['order']) for r in prior if not r['valid']}
    os.environ['LEAN_NUM_THREADS']='1'
    jobs=[(*k,origin,out,args.plugin.resolve(),valid[k],args.timeout,args.repair_failed) for k in sorted(todo)]
    with receipt.open('a') as stream, ProcessPoolExecutor(args.workers) as pool:
        pending=[pool.submit(replay,j) for j in jobs]
        for future in as_completed(pending):
            row=future.result()
            stream.write(json.dumps(row)+'\n');stream.flush()
            if not row['valid']:print(row['word'],row['order'],'failed',row['returncode'],flush=True)

if __name__=='__main__':main()

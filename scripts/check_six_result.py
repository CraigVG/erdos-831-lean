"""Compile the group implications and final equality from checked case objects.

Run under the pinned Lean-SMT environment, with the root project's compiled
modules and the replay output's module directory on LEAN_PATH.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib,json,subprocess,sys
from combine_six_proofs import build

def main(transcript,root):
    expected={(r['word'],r['order']) for r in map(json.loads,transcript.read_text().splitlines()) if r['result']=='unsat'}
    records={(r['word'],r['order']):r for r in map(json.loads,(root/'checked.jsonl').read_text().splitlines()) if r['valid']}
    if len(expected)!=2330 or expected!=set(records):raise SystemExit('Missing certified case objects')
    for (word,order),row in records.items():
        source=root/'SixReplay'/f'C{word}_{order}.lean'
        if hashlib.sha256(source.read_bytes()).hexdigest()!=row['source_sha256']:
            raise SystemExit('Source checksum mismatch: '+str(source))
    build(transcript,root)
    out=root/'.lake/build/lib/lean'
    (out/'SixReplay/Groups').mkdir(parents=True,exist_ok=True)
    def compile(source):
        module=source.relative_to(root).with_suffix('.olean')
        log=root/'logs'/('aggregate-'+source.stem+'.log')
        with log.open('w') as stream:
            code=subprocess.run(['lean','--root='+str(root),'-o',str(out/module),str(source)],
                                stdout=stream,stderr=subprocess.STDOUT).returncode
        if code:raise RuntimeError(str(log))
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compile,sorted((root/'SixReplay/Groups').glob('G*.lean'))))
    compile(root/'SixReplay.lean')
    text=(root/'logs/aggregate-SixReplay.log').read_text()
    for name in ('lower_six','h_six'):
        line=f"'Erdos831.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if line not in text:raise RuntimeError('Missing clean axiom report for '+name)
        print(line)

if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]).resolve())

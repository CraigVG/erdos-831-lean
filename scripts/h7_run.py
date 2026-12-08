"""Run inside the Lean environment with plugin path as argv[1] and generated files in cwd."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys

def check(p):
    timer=p.with_suffix('.time')
    run=subprocess.run(['/usr/bin/time','-o',str(timer),'-f','%e %M','timeout','120',
                        'lean','--plugin='+sys.argv[1],str(p)],capture_output=True,text=True)
    out=run.stdout+run.stderr
    p.with_suffix('.log').write_text(out)
    seconds,rss=timer.read_text().splitlines()[-1].split()
    accepted=run.returncode==0 and '[propext, Classical.choice, Quot.sound]' in out and 'sorryAx' not in out
    return dict(case=p.stem,seconds=float(seconds),rss_kib=int(rss),code=run.returncode,accepted=accepted,
                diagnostic='' if accepted else out[-400:])
patterns=sys.argv[2:] or ['M[0-9]*.lean','F[0-9]*.lean']
files=[p for pattern in patterns for p in sorted(Path('.').glob(pattern))]
with ThreadPoolExecutor(40) as pool:
    for receipt in pool.map(check, files):
        print(json.dumps(receipt),flush=True)

"""Select case IDs from the independent verification archive. Run with verification/ as argv[1]."""
import gzip
import json
from pathlib import Path
import random
import sys

root = Path(sys.argv[1])
e = root / 'six-seven/evidence'
rows = [json.loads(l) for l in (e/'metric-recheck.jsonl').read_text().splitlines()]
recheck = {(r['word'],r['engine']):r['statuses'] for r in rows}
masks, full, terminal = [], [], []
with gzip.open(e/'seven-decisions.tsv.gz','rt') as stream:
    for line in stream:
        _, row, a, b, x, y = line.rstrip().split('\t')
        w, *ms = row.split()
        if x == y == '-':
            masks.extend((w,m) for m,c in zip(ms,a,strict=True) if c=='u')
        else:
            excluded = [s=='u'*len(ms) or recheck.get((w,k))==['unsat']*len(ms)
                        for s,k in [(x,'z3'),(y,'cvc5')]]
            assert excluded[0]==excluded[1]
            (full if excluded[0] else terminal).append((w,ms))
assert (len(masks),len(full),len(terminal))==(160285,842,7)
rng = random.Random(83107)
print(json.dumps(dict(mask=rng.sample(sorted(masks),200),full=rng.sample(sorted(full),20),
                      terminal=sorted(terminal)),indent=1))

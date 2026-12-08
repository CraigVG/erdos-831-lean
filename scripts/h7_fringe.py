"""Specialize the 21 five-point tables to two free colex digits and check the resulting search in Lean."""
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import json,sys

archive=Path(sys.argv[1])
sample=json.loads(Path(sys.argv[2]).read_text())
ranked=set()
for k in range(4,8):
    for line in (archive/f'spectrum{k}.jsonl').read_text().splitlines():
        r=json.loads(line)
        for order in r['orders']:
            for labels in combinations('0123456',k):
                ranked.add(''.join(labels[order.index(c)] for c in r['word']))
assert len(ranked)==124968
five=list(combinations(range(5),3))
perms=[[five.index(tuple(sorted(p[v] for v in t))) for t in five] for p in permutations(range(5))]
@lru_cache(None)
def allowed(w):
    return any(''.join(w[i] for i in p) in ranked for p in perms)
tris=list(combinations(range(7),3))
last=sorted(tris,key=lambda t:t[::-1])[-2:]
lines=['import Std','def lookup (a b : Nat) (r : Nat × Nat) : Bool :=',
       '  let i := (if r.1 % 2 = 1 then a else 0) + (if r.1 ≥ 2 then 7*b else 0)',
       '  r.2.testBit i',
       'def fringe (rs : List (Nat × Nat)) := (List.range 49).filter fun i => rs.all (lookup (i%7) (i/7))']
for idx,(w,_) in enumerate(sample['mask'][:12]):
    local=[]
    for vertices in combinations(range(7),5):
        ts=list(combinations(vertices,3))
        flags=sum(1<<i for i,t in enumerate(last) if t in ts)
        bitmap=0
        for a,b in product(range(7) if flags&1 else [0],range(7) if flags&2 else [0]):
            word=''.join(str((a,b)[last.index(t)]) if t in last else w[tris.index(t)] for t in ts)
            if allowed(word): bitmap|=1<<(a+7*b)
        local.append((flags,bitmap))
    expected=[a+7*b for b in range(7) for a in range(7) if all(
        bits & (1<<((a if f&1 else 0)+(7*b if f&2 else 0))) for f,bits in local)]
    assert int(w[tris.index(last[0])])+7*int(w[tris.index(last[1])]) in expected
    lines.append(f'theorem fringe{idx} : fringe {local} = {expected} := by decide')
lines.append('#print axioms fringe11')
Path('H7Fringe.lean').write_text('\n'.join(lines)+'\n')

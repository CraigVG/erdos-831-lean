"""Emit kernel decide probes for last-digit canonicality and a two-table sign join."""
from itertools import combinations, permutations
from pathlib import Path
import json,sys
sample=json.loads(Path(sys.argv[1]).read_text())
tri=list(combinations(range(7),3))
co=sorted(combinations(range(6),3),key=lambda t:t[::-1])
maps=[[co.index(tuple(sorted(p[i] for i in t))) for t in co] for p in permutations(range(6))]
lines=['import Std','set_option maxRecDepth 65536','set_option maxHeartbeats 0',
       'def maps : List (List Nat) := '+str(maps),
       'def canon (w : List Nat) := maps.all fun p => decide (w ≤ p.map (fun i => w[i]!))',
       'def keep (p : List Nat) := (List.range 7).filter fun c => let w := p ++ [c]; (w.eraseDups.length ≥ 5) && canon w']
for i,(word,_) in enumerate(sample['mask'][:12]):
    w=[int(word[tri.index(t)]) for t in co]
    w=min([w[j] for j in p] for p in maps)
    prefix=w[:-1]
    keep=[]
    for c in range(7):
        x=prefix+[c]
        if len(set(x))>=5 and all(x<=[x[j] for j in p] for p in maps): keep.append(c)
    lines.append(f'theorem prefix{i} : keep {prefix} = {keep} := by decide')
lines.append('#print axioms prefix11')
Path('H7Prefix.lean').write_text('\n'.join(lines)+'\n')
lines=['import Std','abbrev Mask := Nat × Nat',
       'def join (a b : Mask) : Option Mask := if ((a.2 ^^^ b.2) &&& a.1 &&& b.1) == 0 then some (a.1 ||| b.1, a.2 ||| b.2) else none',
       'def cross (a b : List Mask) := (a.flatMap fun x => b.filterMap (join x)).eraseDups']
q=list(combinations(range(7),4))
def project(u,v,vertices):
    bits=sum(1<<i for i,t in enumerate(tri+q) if set(t)<=set(vertices))
    return u&bits,v&u&bits
for i,(word,ms) in enumerate(sample['full']):
    if '*' in ms: continue
    raw=[list(map(lambda x:int(x,16),m.split(','))) for m in ms]
    def side(vertices):
        return sorted({project(h<<64|l,vh<<64|vl,vertices) for h,l,vh,vl in raw})
    a,b=side(range(5)),side(range(2,7))
    out=[]
    for u,v in a:
        for t,s in b:
            if (v^s)&u&t==0 and (u|t,v|s) not in out: out.append((u|t,v|s))
    lines.append(f'theorem signs{i} : cross {a} {b} = {out} := by decide')
lines.append('#print axioms '+lines[-1].split()[1])
Path('H7Sign.lean').write_text('\n'.join(lines)+'\n')

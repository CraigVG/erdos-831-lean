"""Emit coverage masks. Lean recomputes each mask and checks their complete union."""
from pathlib import Path
from itertools import permutations
import json,sys
import five

def literal(ds):return '['+','.join(map(str,ds))+']'
def build(out):
    out.mkdir(exist_ok=True)
    reps=[]
    for colors in range(1,5):
        seen=set()
        for w in five.words(10,colors):
            if w in seen:continue
            seen.update(five.norm(w[i] for i in p) for p in five.relab)
            reps.append(w)
    names=list(permutations(range(4)))
    base=['module','','public import Erdos831.OrbitFour','','@[expose] public section',
          'namespace Erdos831.RankedPlane.Coverage','set_option maxRecDepth 65536','set_option maxHeartbeats 8000000']
    shards=[]
    for start in range(0,len(reps),4):
        mask=0
        group=reps[start:start+4]
        for w in group:
            for c in names:
                cw=[c[v] for v in w]
                for p in five.relab:
                    n=sum(cw[ix]<<(2*j) for j,ix in enumerate(p))
                    mask |= 1<<n
        words=[hex((mask>>i)%(1<<1024)) for i in range(0,mask.bit_length(),1024)]
        g=start//4
        shards.append(g)
        lines=base+[f'def rows{g} : List (List Nat) := '+literal(map(literal,group)),
                    f'def value{g} := limbs '+literal(words),
                    f'theorem check{g} : maskOf rows{g} = value{g} := by decide +kernel',
                    'end Erdos831.RankedPlane.Coverage']
        (out/f'Part{g}.lean').write_text('\n'.join(lines)+'\n')
    lines=['module','']+[f'public import Erdos831.FourCoverage.Part{g}' for g in shards]+base[3:]
    lines += ['def shards : List (List (List Nat) × Nat) := '+literal(f'(rows{g},value{g})' for g in shards),
              'theorem correct (s) (h : s ∈ shards) : maskOf s.1=s.2 := by',
              '  simp only [shards,List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with '+' | '.join('rfl' for _ in shards)]
    lines+=['  · exact check'+str(g) for g in shards]
    lines+=['theorem full : groupBits (shards.map Prod.snd) = 2^(4^10)-1 := by decide +kernel',
            '#print axioms full','end Erdos831.RankedPlane.Coverage']
    (out/'Result.lean').write_text('\n'.join(lines)+'\n')
    print(len(reps),'orbit representatives;',len(shards),'shards',flush=True)

if __name__=='__main__':build(Path(sys.argv[1]))

"""Emit coverage masks. Lean recomputes each mask and checks their complete union."""
from pathlib import Path
from itertools import permutations
import re,sys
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
    result(out,shards,base)
    print(len(reps),'orbit representatives;',len(shards),'shards',flush=True)

def result(out,shards,base):
    # Each block proves the contribution of eight orbit masks. Checking the
    # complete million-bit union in one reduction uses much more memory.
    batches=[shards[i:i+8] for i in range(0,len(shards),8)]
    suffix=[0]*(len(batches)+1)
    for i in reversed(range(len(batches))):
        suffix[i]=suffix[i+1]
        for k in batches[i]:
            body=(out/f'Part{k}.lean').read_text()
            ds=re.search(r'def value\d+ := limbs \[(.*)\]',body)[1].split(',')
            suffix[i] |= int.from_bytes(b''.join(int(d,16).to_bytes(128,'little') for d in ds),'little')
    assert suffix[0] == (1 << (4**10))-1
    bounds=base+['def bound0 : Nat := 2^(4^10)-1']
    for i in range(1,len(batches)):
        mask=suffix[i]
        bounds += [f'def bound{i} := limbs '+literal(hex((mask>>j) % (1<<1024))
                   for j in range(0,mask.bit_length(),1024))]
    bounds += [f'def bound{len(batches)} : Nat := 0',
        'theorem append_tail (xs ys : List Nat) {tail : Nat} (h : groupBits ys = tail) :',
        '    groupBits (xs ++ ys) = groupBits (xs ++ [tail]) := by',
        '  induction xs with',
        '  | nil => simpa [groupBits] using h',
        '  | cons a xs ih =>',
        '    change a ||| groupBits (xs ++ ys) = a ||| groupBits (xs ++ [tail])',
        '    rw [ih]', 'end Erdos831.RankedPlane.Coverage']
    (out/'Boundaries.lean').write_text('\n'.join(bounds)+'\n')
    for i,batch in enumerate(batches):
        lines=['module','','public import Erdos831.FourCoverage.Boundaries']
        lines += [f'public import Erdos831.FourCoverage.Part{k}' for k in batch]+base[3:]
        lines += [f'def batch{i} : List Nat := '+literal(f'value{k}' for k in batch),
            f'theorem block{i} : groupBits (batch{i} ++ [bound{i+1}]) = bound{i} := by decide +kernel',
            f'theorem prefix{i} {{ys : List Nat}} (h : groupBits ys = bound{i+1}) :',
            f'    groupBits (batch{i} ++ ys) = bound{i} := (append_tail _ _ h).trans block{i}',
            'end Erdos831.RankedPlane.Coverage']
        (out/f'Block{i}.lean').write_text('\n'.join(lines)+'\n')
    lines=['module','']+[f'public import Erdos831.FourCoverage.Block{g}' for g in range(len(batches))]+base[3:]
    lines += ['def shards : List (List (List Nat) × Nat) := '+literal(f'(rows{g},value{g})' for g in shards),
              'private def Covers (ss : List (List (List Nat) × Nat)) := ∀ s ∈ ss, maskOf s.1 = s.2',
              'private theorem addShard {rows value tail} (head : maskOf rows = value) (rest : Covers tail) :',
              '    Covers ((rows,value)::tail) := List.forall_mem_cons.mpr ⟨head,rest⟩',
              'theorem correct : ∀ s ∈ shards, maskOf s.1 = s.2 :=']
    lines += [f'  addShard check{g} <|' for g in shards] + ['  fun _ h => False.elim (List.not_mem_nil h)']
    lines+=['theorem full : groupBits (shards.map Prod.snd) = 2^(4^10)-1 := by',
            '  change groupBits ('+' ++ '.join(f'batch{i}' for i in range(len(batches)))+' ++ []) = bound0',
            '  exact '+''.join(f'prefix{i} (' for i in range(len(batches)))+'rfl'+')'*len(batches),
            '#print axioms full','end Erdos831.RankedPlane.Coverage']
    (out/'Result.lean').write_text('\n'.join(lines)+'\n')

if __name__=='__main__':build(Path(sys.argv[1]))

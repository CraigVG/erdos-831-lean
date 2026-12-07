"""Build the six-point join checker inputs from the archived 2,376 order decisions."""
from pathlib import Path
from itertools import permutations,combinations
import sys,json
rows=[json.loads(l) for l in Path(sys.argv[1]).read_text().splitlines()]
assert len(rows)==2376 and len({(r['word'],r['order']) for r in rows})==2376
words=sorted({''.join(str(r['order'].index(c)) for c in r['word']) for r in rows if r['result']!='unsat'})
assert len(words)==46
def lit(w):return '['+','.join(w)+']'
def pack(ds):return sum(int(d)*4**i for i,d in enumerate(ds))
t=list(combinations(range(5),3))
ps=[[t.index(tuple(sorted(p[i] for i in tr))) for tr in t] for p in permutations(range(5))]
masks=[0]*256
for a in words:
 for p in ps:
  w=[a[i] for i in p]
  q=pack(w[i] for i in [0,1,3,6]);e=pack(w[i] for i in [2,4,7,5,8,9])
  masks[q]|=1<<e
out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
head='module\n\npublic import Erdos831.Join\n\n@[expose] public section\n\nnamespace Erdos831.Join\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n'
lines=[head,'def inputs : List (List Nat) := ['+','.join(map(lit,words))+']',
       'def masks : List Nat := ['+','.join(map(hex,masks))+']','def mask (n : Nat) := masks[n]!',
       'theorem mask_cover : (projections inputs).all (fun e => (mask e.1).testBit e.2) = true := by decide +kernel','end Erdos831.Join']
(out/'Data.lean').write_text('\n'.join(lines)+'\n')
for g in range(6):
 lines=['module','','public import Erdos831.SixJoin.Data','','@[expose] public section','','namespace Erdos831.Join','set_option maxRecDepth 32768','set_option maxHeartbeats 4000000']
 for i in range(g*8,min(g*8+8,len(words))):
  lines.append(f'theorem checked{i} : rowCheck mask {lit(words[i])} = true := by decide +kernel')
 lines.append('end Erdos831.Join')
 (out/f'Part{g}.lean').write_text('\n'.join(lines)+'\n')
lines=['module','']+[f'public import Erdos831.SixJoin.Part{g}' for g in range(6)]+['','@[expose] public section','']
lines+=['namespace Erdos831.Join',
'''theorem six_join {a : List Nat} (ha : a ∈ inputs) {lo hi : Nat} (hl : lo<4096) (hh : hi<256)
    (dels : ∀ d : Fin 5, ((quadKeys a)[d.val]!,extension lo hi d.val) ∈ projections inputs) : False := by
  have H : rowCheck mask a = true := by
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with '''+' | '.join(['rfl']*46)]
lines += ['    · exact checked'+str(i) for i in range(46)]
lines += ['  have keep (d : Fin 5) := List.all_eq_true.mp mask_cover _ (dels d)',
          '  exact noExtension_sound H hl hh (keep 0) (keep 1) (keep 2) (keep 3) (keep 4)',
          '#print axioms six_join','end Erdos831.Join']
(out/'Result.lean').write_text('\n'.join(lines)+'\n')
print('Named rows:',sum(x.bit_count() for x in masks))

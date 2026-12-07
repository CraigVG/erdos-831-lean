"""Assemble checked geometric exclusions into the six-point lower bound."""
import json,sys
from pathlib import Path

def build(transcript,root):
    rows=[r for r in map(json.loads,transcript.read_text().splitlines()) if r['result']=='unsat']
    def number(r):return sum(r['order'].index(d)*4**j for j,d in enumerate(r['word']))
    rows.sort(key=number)
    assert len(rows)==len(set(map(number,rows)))==2330
    package=root/'SixReplay'
    groups=package/'Groups'
    groups.mkdir(exist_ok=True,parents=True)
    indices=[]
    for start in range(0,len(rows),16):
        batch=rows[start:start+16];g=start//16
        indices.append(g)
        ns=[r['word']+'_'+r['order'] for r in batch]
        src=['module','']+[f'public import SixReplay.C{n}' for n in ns]+[
                '','@[expose] public section','namespace Erdos831.RankedPlane.Replay',
                f'def bucket{g} : List Nat := ['+','.join(str(number(r)) for r in batch)+']',
                f'theorem sound{g} (n : Nat) (h : n ∈ bucket{g}) : Excluded n := by',
                f'  simp only [bucket{g},List.mem_cons,List.not_mem_nil,or_false] at h',
                '  rcases h with '+' | '.join('rfl' for _ in ns)]
        src += [f'  · exact excluded_{n}' for n in ns]+['end Erdos831.RankedPlane.Replay']
        (groups/f'G{g}.lean').write_text('\n'.join(src)+'\n')
    src=['module','','public import Erdos831.Classification']+[f'public import SixReplay.Groups.G{g}' for g in indices]+[
        '','@[expose] public section','namespace Erdos831.RankedPlane.Replay','set_option maxRecDepth 32768',
        'def buckets := ['+','.join('bucket'+str(g) for g in indices)+']',
        'theorem complete : buckets.flatten = Filters.rejected := by decide +kernel',
        'private def Sound (bs : List (List Nat)) := ∀ l ∈ bs, ∀ n ∈ l, Excluded n',
        'private theorem addBucket {l t} (head : ∀ n ∈ l, Excluded n) (tail : Sound t) :',
        '    Sound (l::t) := List.forall_mem_cons.mpr ⟨head,tail⟩',
        'private theorem allBuckets : Sound buckets :=']
    src += [f'  addBucket sound{g} <|' for g in indices] + ['  fun _ h => False.elim (List.not_mem_nil h)']
    src += ['theorem checked (n : Nat) (h : n ∈ Filters.rejected) : Excluded n := by',
            '  rw [←complete] at h','  obtain ⟨l,hl,h⟩ := List.mem_flatten.mp h','  exact allBuckets l hl n h']
    src+=['end Erdos831.RankedPlane.Replay','namespace Erdos831',
          'theorem lower_six : 5 ≤ h 6 := RankedPlane.lower_six_of_exclusions RankedPlane.Replay.checked',
          'theorem h_six : h 6 = 5 := Nat.le_antisymm Six.upper_six lower_six',
          '#print axioms lower_six','#print axioms h_six','end Erdos831']
    (root/'SixReplay.lean').write_text('\n'.join(src)+'\n')
if __name__=='__main__':build(Path(sys.argv[1]),Path(sys.argv[2]))

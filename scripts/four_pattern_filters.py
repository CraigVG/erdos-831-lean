"""Discharge the unordered five-point prefilters from four explicit geometric motifs."""
from itertools import combinations,permutations
from pathlib import Path
import json,sys
import five

def literal(w):return '['+','.join(map(str,w))+']'

def motif(w):
    for v in permutations(range(5)):
        a,b,c,d,e=v
        def at(t):return w[five.T.index(tuple(sorted(t)))]
        options=[
          ('chord_forbidden',[(a,b,c),(a,b,d),(a,b,e)],[]),
          ('quad_forbidden',[(a,b,c),(a,b,d),(a,c,d)],[(b,c,d)]),
          ('cycle_forbidden',[(e,a,b),(e,b,c),(e,c,d),(e,d,a)],[(a,b,d),(c,b,d)]),
          ('pentagon_forbidden',[(a,b,c),(b,c,d),(c,d,e),(d,e,a),(e,a,b)],[])]
        for theorem,same,others in options:
            if len({at(t) for t in same})!=1:continue
            second=[at(t) for t in others]
            if second and second[-1]==(second[0] if len(second)>1 else at(same[0])):continue
            ne=(second[0] if len(second)>1 else at(same[0]),second[-1]) if second else None
            return v,theorem,same+others,ne

def build(transcript,out):
    out.mkdir(exist_ok=True)
    rows=list(map(json.loads,transcript.read_text().splitlines()))
    nums=sorted(sum(row['order'].index(c)*4**i for i,c in enumerate(row['word']))
                for row in rows if row['result']=='unsat')
    assert len(set(nums))==len(nums)==2330
    base=['module','','public import Erdos831.FaceAccess','','@[expose] public section',
          'namespace Erdos831.RankedPlane.Filters','set_option maxRecDepth 32768','set_option maxHeartbeats 8000000']
    (out/'Data.lean').write_text('\n'.join(base+['def rejected : List Nat := '+literal(nums),
        'def Allowed (r : List Nat) := ∀ F : Frame, ∀ c ∈ Laurent.perms 4, Fits F (renamed r c) →',
        '  renamed r c ∈ Join.inputs ∨ Join.pack4 (renamed r c) ∈ rejected','end Erdos831.RankedPlane.Filters'])+'\n')
    reps=[]
    for k in range(1,5):
        seen=set()
        for w in five.words(10,k):
            if w in seen:continue
            seen.update(five.norm(w[i] for i in p) for p in five.relab)
            reps.append(w)
    shards=[]
    for start in range(0,len(reps),4):
        g=start//4
        lines=base[:]
        lines[2:3]=['public import Erdos831.Filters.Data',f'public import Erdos831.FourCoverage.Part{g}']
        for j,w in enumerate(reps[start:start+4],start):
            row=literal(w)
            lines += [f'theorem allowed{j} : Allowed {row} := by','  intro F c hc H']
            m=motif(w)
            if m:
                v,th,tri,ne=m
                lines+=['  exfalso',
                        '  let v := tablePerm (!'+literal(v)+' : Fin 5 → Fin 5) (by decide +kernel)',
                        '  let G := F.reindex v']
                for t,face in enumerate(tri):
                    a,b,d=face
                    lines += [f'  have h{t} := face_access F H (a := {a}) (b := {b}) (c := {d}) (by decide) (by decide) (by decide)']
                diff=f'(named_injective c hc |>.ne (by decide : ({ne[0]} : Fin 4) ≠ {ne[1]})) ' if ne else ''
                r=w[five.T.index(tuple(sorted(tri[0])))]
                lines+=['  exact G.'+th+f' (x := named c {r}) '+diff+' '.join('h'+str(i) for i in range(len(tri)))]
            elif len(set(w))<4:
                a=next(c for c in range(4) if c not in w)
                lines+=['  exfalso',
                    f'  obtain ⟨i,hi⟩ := fits_surjective F (w := renamed {row} c) (by simp [renamed]) (renamed_lt c hc _) H (named c {a})',
                    f'  have bound : ∀ j : Fin 10, Fin.ofNat 4 ({row} : List Nat)[j.val]! ≠ ({a}:Fin 4) := by decide +kernel',
                    f'  have same : ∀ j : Fin 10, Fin.ofNat 4 (renamed {row} c)[j.val]! = named c (Fin.ofNat 4 ({row}:List Nat)[j.val]!) := by intro j; fin_cases j <;> rfl',
                    '  exact bound i (named_injective c hc ((same i).symm.trans hi))']
            else:
                assert five.filters(w)
                lines+=[f'  have h : (Laurent.perms 4).all (fun c => decide (renamed {row} c ∈ Join.inputs ∨ Join.pack4 (renamed {row} c) ∈ rejected)) := by decide +kernel',
                        '  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)']
        js=list(range(start,min(start+4,len(reps))))
        lines += [f'theorem part{g} (r : List Nat) (hr : r ∈ Coverage.rows{g}) : r.length=10 ∧ Allowed r := by',
                  f'  simp only [Coverage.rows{g},List.mem_cons,List.not_mem_nil,or_false] at hr',
                  '  rcases hr with '+' | '.join('rfl' for _ in js)]
        lines += [f'  · exact ⟨rfl,allowed{j}⟩' for j in js]
        lines+=['end Erdos831.RankedPlane.Filters']
        (out/f'Part{g}.lean').write_text('\n'.join(lines)+'\n')
        shards.append(g)
    result(out,shards,base)

def result(out,shards,base):
    lines=base[:]
    lines[2:3]=['public import Erdos831.FourCoverage.Result']+[f'public import Erdos831.Filters.Part{g}' for g in shards]
    lines+=['private def Classified (ss : List (List (List Nat) × Nat)) :=',
            '  ∀ s ∈ ss, ∀ r ∈ s.1, r.length = 10 ∧ Allowed r',
            'private theorem addShard {rows value tail} (head : ∀ r ∈ rows, r.length = 10 ∧ Allowed r)',
            '    (rest : Classified tail) : Classified ((rows,value)::tail) :=',
            '  List.forall_mem_cons.mpr ⟨head,rest⟩',
            'private theorem allShards : Classified Coverage.shards :=']
    lines += [f'  addShard part{g} <|' for g in shards] + ['  fun _ h => False.elim (List.not_mem_nil h)']
    lines += ['theorem classify (r) (hr : r ∈ Coverage.shards.flatMap Prod.fst) : r.length=10 ∧ Allowed r := by',
              '  obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp hr','  exact allShards s hs r hr']
    lines += ['end Erdos831.RankedPlane.Filters']
    (out/'Result.lean').write_text('\n'.join(lines)+'\n')

if __name__=='__main__':build(Path(sys.argv[1]),Path(sys.argv[2]))

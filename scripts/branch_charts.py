"""Produce the checked sign-split tree linking the seven remaining words to charts."""
import json
import sys
from pathlib import Path
from direction_certificates import (basis, solve, rows, guards, zero, unit, combine, literal)
from branch_inputs import mkraw
from verify831 import EDGES,VARIABLES,chord_relations,slope_branches,equations
import sympy as sp

def build(word,details):
    W=literal(word)
    source=[f'theorem geometric_{word} (L : Labelled {W}) : False := by',
            '  let x := baseSlopes L.p','  have nz : ∀ i, x i ≠ 0 := base_ne L',
            f'  let rs := wordRows {W}', '  have valid : ∀ r ∈ rs, Holds (mon x) r := relations_valid L']
    start=[(1,tuple(int(i==j) for i in range(9))) for j in range(-1,9)]
    initial,joins=chord_relations(tuple(map(int,word)))
    leaves={tuple(sl):k for k,(sl,r) in enumerate(slope_branches(start,initial))}
    imports=set()
    def visit(live, slopes, local, signed, rs, valid, indent, depth):
        emit=lambda s:source.append(' '*indent+s)
        B=basis(signed)
        def derive(target,sgn,kind):
            c=solve(B,target,sgn)
            assert c is not None
            return f'derives_sound (mon_evaluation x nz) (rs := {rs}) (cs := {literal(c)}) (r := {kind}) (by decide +kernel) {valid}'
        for j,v in enumerate(guards()):
            c=solve(B,v,0)
            if c is not None:
                emit(f'exact check_sound (mon_evaluation x nz) guardRows (fun _ => guard_valid L) {rs} (.guard {j} {literal(c)}) (by decide +kernel) {valid}')
                return
        if solve(B,zero,1) is not None:
            c=solve(B,zero,1)
            emit(f'exact check_sound (mon_evaluation x nz) guardRows (fun _ => guard_valid L) {rs} (.conflict {literal(c)}) (by decide +kernel) {valid}')
            return
        local=[(sgn,v) for sgn,v in local if any(v)]
        pivots=[(sum(map(abs,v)),abs(sum(v)),i,j) for i,(_,v) in enumerate(local) for j,k in enumerate(v) if abs(k)==1]
        if pivots:
            _,_,i,j=min(pivots);sgn,v=local[i]
            def subst(e):
                s,r=e;k=r[j]*v[j]
                return s*sgn**(k%2),tuple(x-k*y for h,(x,y) in enumerate(zip(r,v)) if h!=j)
            visit(live[:j]+live[j+1:],[subst(e) for e in slopes],[subst(e) for k,e in enumerate(local) if k!=i],signed,rs,valid,indent,depth)
            return
        for i,(sgn,v) in enumerate(local):
            if sgn==1 and all(k%2==0 for k in v):
                half=tuple(k//2 for k in v)
                exp=tuple(half[live.index(j)] if j in live else 0 for j in range(9))
                V='!'+literal(exp)
                expr=derive(tuple(2*x for x in exp),0,f'((2:ℤ) • {V},false)')
                emit(f'rcases split_square (mon_evaluation x nz) {V} ({expr}) with split{depth} | split{depth}')
                for sign in (1,-1):
                    neg=0 if sign==1 else 1
                    rel=f'({V},{str(bool(neg)).lower()})'
                    emit('·')
                    nr=f'rs{depth}';ng=f'valid{depth}'
                    emit(f'  let {nr} : List Rel := {rel}::{rs}')
                    emit(f'  have {ng} : ∀ r ∈ {nr}, Holds (mon x) r := by')
                    emit('    intro r hr; rcases List.mem_cons.mp hr with rfl | hr')
                    emit(f'    · exact split{depth}')
                    emit(f'    · exact {valid} _ hr')
                    visit(live,slopes,local[:i]+[(sign,half)]+local[i+1:],[(exp,neg)]+signed,nr,ng,indent+2,depth+1)
                return
        k=leaves[tuple(slopes)]
        assert not isinstance(equations(slopes,local,joins),str)
        imports.add(f'Erdos831.Charts.C{word}_{k}')
        emit(f'apply chart_{word}_{k} L '+' '.join(f'(x {j})' for j in live)+' '+' '.join(f'(nz {j})' for j in live))
        for (a,b),(sgn,rem) in zip(EDGES,slopes):
            exp=tuple(rem[live.index(j)] if j in live else 0 for j in range(9))
            c=solve(B,combine((1,unit(a,b)),(-1,exp)),int(sgn==-1))
            assert c is not None
            emit(f'· rw [← mon_edge L (by decide : {a}<5) (by decide : {b}<5) (by decide : {a}≠{b})]')
            emit(f'  have h := chart_entry nz {valid} (a := edge {a} {b}) (v := !{literal(exp)}) (b := {str(sgn==-1).lower()}) {literal(c)} (by decide +kernel)')
            emit('  change mon x _ = _')
            emit('  rw [h,mon_nine]')
            expanded='1'
            for j in reversed(range(9)):
                expanded=f'x {j} ^ ({exp[j]} : ℤ) * ({expanded})'
            emit(f'  change ({sgn}:ℂ) * ({expanded}) = _')
            emit('  norm_num')
            emit('  all_goals try field_simp [nz]')
            emit('  all_goals ring')
    visit(list(range(9)),start,initial,rows(word),'rs','valid',2,0)
    return sorted(imports),source

if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())['patterns'];out=Path(sys.argv[2])
    for w,details in data.items():
        if w=='0011221220' or all(isinstance(e,str) for e in details):continue
        imports,src=build(w,details)
        (out/f'W{w}.lean').write_text('\n'.join(['module','']+['public import '+i for i in imports]+['','@[expose] public section','','namespace Erdos831.Laurent','set_option maxHeartbeats 4000000','set_option maxRecDepth 8192']+src+[f'#print axioms geometric_{w}','end Erdos831.Laurent'])+'\n')

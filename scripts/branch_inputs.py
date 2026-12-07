"""Connect reduced polynomial inputs to normalized geometry on a direction chart."""
from itertools import combinations
from pathlib import Path
import sys
import json
import sympy as sp
from verify831 import (VARIABLES,TRIPLES,EDGES,QUADS,chord_relations,slope_branches,equations)
from reduced_certificates import lean,Writer
from direction_certificates import literal

def mkraw(p):
    n,d=sp.cancel(p).as_numer_denom()
    return lean(n) if d==1 else '('+lean(n)+'/'+lean(d)+')'

def args(**kwargs):
    return ' '.join(f'({k} := {v})' for k,v in kwargs.items())
def auto(n):
    return ' '.join(['(by decide +kernel)']*n)

def branch(w,k,sl,more,joins):
    data=equations(sl,more,joins)
    if isinstance(data,str):return ''
    eqs,guards=data
    vs=VARIABLES[:len(sl[0][1])]
    vals={e:s*sp.prod(t**i for t,i in zip(vs,v)) for e,(s,v) in zip(EDGES,sl)}
    def val(i,j):return vals[tuple(sorted((i,j)))]
    def v(i,j):return mkraw(val(i,j))
    name='chart_'+w+'_'+str(k)
    src=[f'theorem {name} (L : Labelled {literal(w)}) ('+' '.join(map(str,vs))+' : ℂ)']
    for a in vs:src.append(f'    (nz{a} : {a} ≠ 0)')
    hs=[]
    for i,j in EDGES:
        h=f't{i}{j}';hs.append(h)
        src.append(f'    ({h} : normSlope L.p {i} {j} = {v(i,j)})')
    src[-1]+=' : False := by'
    for i,j in EDGES:
        src+= [f'  have t{j}{i} : normSlope L.p {j} {i} = {v(i,j)} := (normSlope_comm _ _ _).trans t{i}{j}']
        hs.append(f't{j}{i}')
    simp='simp only ['+','.join(hs)+']'
    known={a:'nz'+str(a) for a in vs}
    def nzpoly(p):return Writer().product_nz(p,known)
    assoc={}
    ns=0
    def guard(raw,sym,proof):
        nonlocal ns
        n,d=sp.cancel(sym).as_numer_denom()
        nm='nzG'+str(ns);ns+=1
        src.append(f'  have {nm} : {raw} ≠ 0 := by simpa only ['+','.join(hs)+f'] using ({proof})')
        assoc[sym]=nm
        for f,_ in sp.factor_list(n)[1]:
            if f in known:continue
            h='factor'+str(len(known))
            src.extend([f'  have {h} : {lean(f)} ≠ 0 := by',f'    intro he; apply {nm}',
                        f'    calc _ = {lean(f)}*{lean(sp.cancel(n/f))}/{lean(d)} := by field_simp ['+','.join('nz'+str(a) for a in vs)+'] <;> ring',
                        '         _ = 0 := by rw [he]; ring'])
            known[f]=h
    for i,j,k0 in TRIPLES:
        for a,b,c in ((i,j,k0),(j,i,k0),(k0,i,j)):
            x=val(a,b)-val(a,c)
            guard(f'({v(a,b)}-{v(a,c)})',x,'direction_distinct L '+args(i=a,j=b,k=c)+' '+auto(6))
    for i,j,k0,l in QUADS:
        x=val(i,k0)*val(j,l)-val(i,l)*val(j,k0)
        guard(f'({v(i,k0)}*{v(j,l)}-{v(i,l)}*{v(j,k0)})',x,
              'cross_distinct L '+args(i=i,j=j,k=k0,l=l)+' '+auto(10))
    assert all(f in known for f in guards)
    # Supply explicit denominator evidence for field_simp, for factored and
    # expanded forms of subexpressions alike.
    dens={s for s in known}
    for y in list(vals.values())+list(assoc.keys()):
        n,d=sp.cancel(y).as_numer_denom();dens.add(d)
        if y in assoc:dens.add(n)
    denhs=[]
    for d in sorted(dens,key=str):
        if d in known:denhs.append(known[d]);continue
        h='den'+str(len(denhs));denhs.append(h)
        src.append(f'  have {h} : {lean(d)} ≠ 0 := '+nzpoly(d))
    allnz=','.join(denhs+list(assoc.values()))
    qhs=[]
    def equation(rawL,rawR,x,proof,ss):
        n,d=sp.cancel(x).as_numer_denom()
        if n==0:return
        h='e'+str(len(qhs));qhs.append(h)
        src.append(f'  have {h}raw : {rawL} = {rawR} := by simpa only ['+','.join(ss)+f'] using ({proof})')
        src.append(f'  have {h} : {lean(n)} = 0 := by')
        src.append(f'    calc _ = ({rawL}-({rawR}))*{lean(d)} := by field_simp [{allnz}] <;> ring')
        src.append(f'         _ = 0 := by rw [{h}raw,sub_self,zero_mul]')
    assert all(sp.cancel(s*sp.prod(a**i for a,i in zip(vs,v))-1)==0 for s,v in more)
    for i,j,k0,l in QUADS:
        left=[((i,k0),(k0,l)),((i,j),(j,k0)),((i,l),(j,l))]
        right=[((i,l),(k0,l)),((i,j),(j,l)),((i,k0),(j,k0))]
        prod=lambda ls:'*'.join(f'({v(*e)}-{v(*f)})' for e,f in ls)
        prodS=lambda ls:sp.prod(val(*e)-val(*f) for e,f in ls)
        equation(prod(left),prod(right),prodS(left)-prodS(right),'consistency L '+args(i=i,j=j,k=k0,l=l)+' '+auto(10),hs)
    if joins:
        zs=['(0:ℂ)','(1:ℂ)']
        for i in range(2,5):
            zs.append(f'((1-{v(1,i)})/({v(0,i)}-{v(1,i)}))')
            src.append(f'  have z{i} : zx L.p {i} = {zs[i]} := by simpa only ['+','.join(hs)+f'] using (recover_z L (i := {i}) '+auto(3)+')')
        z=[0,1]+[(1-val(1,i))/(val(0,i)-val(1,i)) for i in range(2,5)]
        def rs(t):
            a,b,c=TRIPLES[t]
            return -val(a,b)*val(a,c)*val(b,c)*(z[a]-z[b])**2/(val(a,c)-val(b,c))**2
        def code(t):
            a,b,c=TRIPLES[t]
            return f'(-{v(a,b)}*{v(a,c)}*{v(b,c)}*({zs[a]}-{zs[b]})^2/({v(a,c)}-{v(b,c)})^2)'
        # Normalize each interior rational node separately. The kernel checks
        # a ring identity only after its denominators have been proved nonzero.
        cache={}
        def node(op,left,right=None):
            tag=(op,left,right)
            if tag in cache: return cache[tag]
            if op=='atom':
                sym=sp.sympify(left);raw=mkraw(sym);kids=[]
            else:
                lraw,ls,lh=left; kids=[left]
                if op=='neg': raw='(-'+lraw+')';sym=-ls
                elif op=='sq': raw='('+lraw+')^2';sym=ls**2
                else:
                    rraw,rs,rh=right;kids.append(right)
                    raw='('+lraw+op+rraw+')'
                    sym={'+':lambda:ls+rs,'-':lambda:ls-rs,'*':lambda:ls*rs,'/':lambda:ls/rs}[op]()
            sym=sp.cancel(sym)
            n,d=sym.as_numer_denom()
            h='rat'+str(len(cache))
            frac=lambda v: '('+lean(v.as_numer_denom()[0])+'/'+lean(v.as_numer_denom()[1])+')'
            value=frac(sym)
            src.append(f'  have {h} : {raw} = {value} := by')
            if not kids:
                src.append('    simp')
            else:
                leftflat=frac(ls)
                if op=='neg':
                    exp='(-'+leftflat+')'; trans='congrArg (fun v : ℂ => -v) '+lh
                elif op=='sq':
                    exp='('+leftflat+')^2';trans='congrArg (fun v : ℂ => v^2) '+lh
                else:
                    exp='('+leftflat+op+frac(rs)+')';trans=f'congrArg₂ (fun a b : ℂ => a{op}b) {lh} {rh}'
                src.append(f'    calc _ = {exp} := {trans}')
                N1,D1=ls.as_numer_denom()
                inputs=[D1]
                if len(kids)>1:
                    N2,D2=rs.as_numer_denom();inputs.append(N2 if op=='/' else D2)
                inputs.append(d)
                rule={'+':'add','-':'sub','*':'mul','/':'div','sq':'sq','neg':'neg'}[op]
                src.append('         _ = _ := frac_'+rule+' '+' '.join(nzpoly(p) for p in inputs)+' (by ring)')
            result=raw,sym,h;cache[tag]=result
            return result
        atom=lambda v:node('atom',v)
        def Z(i):
            if i<2:return atom(i)
            return node('/',node('-',atom(1),atom(val(1,i))),node('-',atom(val(0,i)),atom(val(1,i))))
        def R(t):
            a,b,c=TRIPLES[t]
            num=node('*',node('*',node('*',node('neg',atom(val(a,b))),atom(val(a,c))),atom(val(b,c))),node('sq',node('-',Z(a),Z(b))))
            return node('/',num,node('sq',node('-',atom(val(a,c)),atom(val(b,c)))))
        for t,u in joins:
            a,b,c=TRIPLES[t];i,j,k0=TRIPLES[u]
            left,right=R(t),R(u)
            raw,sym,cert=node('-',left,right)
            n,d=sym.as_numer_denom()
            if n==0:continue
            h='e'+str(len(qhs));qhs.append(h)
            src.append(f'  have {h}raw : {left[0]} = {right[0]} := by simpa only ['+','.join(['radiusForm','zx_zero','zx_one L','z2','z3','z4']+hs)+f'] using (radius_join L '+args(a=a,b=b,c=c,i=i,j=j,k=k0,t=t,u=u)+' (by decide +kernel))')
            src.append(f'  have {h} : {lean(n)} = 0 := by')
            src.append(f'    rw [{h}raw,sub_self] at {cert}')
            src.append(f'    exact (div_eq_zero_iff.mp {cert}.symm).resolve_right {nzpoly(d)}')
    assert len(qhs)==len([p for p in eqs if sp.cancel(p)!=0])
    src.append(f'  exact LowerFive.reduced_{w}_{k} '+' '.join(map(str,vs))+' '+' '.join(qhs)+' '+' '.join(known[f] for f in sorted(guards,key=str)))
    return '\n'.join(src)

if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())['patterns']
    out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
    start=[(1,tuple(int(i==j) for i in range(9))) for j in range(-1,9)]
    for word,details in data.items():
        if word=='0011221220' or all(isinstance(e,str) for e in details):continue
        rs,joins=chord_relations(tuple(map(int,word)))
        for k,(v,r) in enumerate(slope_branches(start,rs)):
            code=branch(word,k,v,r,joins)
            if code:
                (out/f'C{word}_{k}.lean').write_text('module\n\npublic import Erdos831.BranchGeometry\npublic import Erdos831.ReducedCases\n\n@[expose] public section\n\nnamespace Erdos831.Laurent\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8192\n'+code+'\nend Erdos831.Laurent\n')

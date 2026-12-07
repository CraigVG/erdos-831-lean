"""Emit Lean polynomial proofs for non-toric slope branches in preprint v1.0.1.

Use PYTHONPATH pointing to verification/five and run on the cloud VM. Equations
are numerator polynomials after the indicated slope substitutions. Lean checks
each identity and both sides of every exceptional linear pivot.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import json
import sympy as sp
from verify831 import VARIABLES, chord_relations, slope_branches, equations

@lru_cache(None)
def lean(p):
    p=sp.sympify(p)
    if len(str(p))>100:
        p=min((p,sp.factor(p),sp.horner(p)),key=lambda z:len(str(z)))
    return '('+str(p).replace('**','^')+(' : ℂ)' if not sp.sympify(p).free_symbols else ')')

def factors(p):
    c,fs=sp.factor_list(p)
    return c,fs

class Writer:
    def __init__(self):
        self.lines=[];self.serial=0

    def name(self):
        self.serial+=1
        return 'h'+str(self.serial)

    def emit(self,indent,line):
        self.lines.append(' '*indent+line)

    def split_nonzero(self,p,h,known,indent):
        for x,k in factors(p)[1]:
            if x in known: continue
            if x==p:
                known[x]=h
                continue
            name=self.name();known[x]=name
            q=sp.cancel(p/x)
            self.emit(indent,f'have {name} : {lean(x)} ≠ 0 := by')
            self.emit(indent+2,f'intro hx; apply {h}')
            self.emit(indent+2,f'linear_combination {lean(q)} * hx')

    def product_nz(self,p,known):
        c,fs=factors(p)
        if c==0: raise ValueError('zero polynomial')
        e='(by norm_num : ('+str(c)+':ℂ) ≠ 0)'
        fact=f'({c}:ℂ)'
        for x,k in fs:
            e=f'(mul_ne_zero {e} (pow_ne_zero {k} {known[x]}))'
            fact+=f'*{lean(x)}^{k}'
        return f'(by rw [show {lean(p)} = {fact} by ring]; exact {e})'

    def close(self,eqs,gs,indent):
        known={}
        for g,h in gs:
            if g == 0:
                self.emit(indent,'exact '+h+' rfl')
                return
            self.split_nonzero(g,h,known,indent)
        reduced={}
        for p,h in eqs:
            if p==0:continue
            left=[x for x,_ in factors(p)[1] if x not in known]
            if not left:
                self.emit(indent,f'exact (show {lean(p)} ≠ 0 from {self.product_nz(p,known)}) {h}')
                return
            v=sp.prod(left)
            if v in reduced:continue
            if v==p:
                reduced[v]=h
                continue
            n=self.name();reduced[v]=n
            self.emit(indent,f'have {n} : {lean(v)} = 0 := by')
            self.emit(indent+2,'by_contra hn')
            extra=known.copy()
            self.split_nonzero(v,'hn',extra,indent+2)
            self.emit(indent+2,f'exact (show {lean(p)} ≠ 0 from {self.product_nz(p,extra)}) {h}')
        pivots=[]
        for i,(p,h) in enumerate(reduced.items()):
            if len(factors(p)[1]) != 1:continue
            for x in sorted(p.free_symbols,key=str):
                if sp.degree(p,x)!=1:continue
                a=sp.expand(p).coeff(x); b=p.subs(x,0)
                must=(a!=0 and all(q in known for q,_ in factors(a)[1])) or (b!=0 and all(q in known for q,_ in factors(b)[1]))
                pivots.append((not must,sp.count_ops(a)+sp.count_ops(b),len(p.free_symbols),i,str(x),x,a,b,p,h))
        if not pivots:
            for (p,h),(q,k) in combinations(reduced.items(),2):
                for x in sorted(p.free_symbols|q.free_symbols,key=str):
                    for sign in (1,-1):
                        v=sp.expand(p+q+sign*x*(p-q))
                        if v!=0 and all(e in known for e,_ in factors(v)[1]):
                            self.emit(indent,f'apply (show {lean(v)} ≠ 0 from {self.product_nz(v,known)})')
                            self.emit(indent,f'linear_combination (1+{lean(sign*x)})*{h}+(1-{lean(sign*x)})*{k}')
                            return
            raise RuntimeError('unclosed system')
        _,_,_,_,_,x,a,b,p,h=min(pivots,key=lambda z:z[:5])
        rest=[(q,k) for q,k in reduced.items() if q!=p]
        name=self.name()
        self.emit(indent,f'by_cases {name} : {lean(a)} = 0')
        self.emit(indent,'·')
        bn=self.name()
        self.emit(indent+2,f'have {bn} : {lean(b)} = 0 := by linear_combination {h}-{x}*{name}')
        self.close(rest+[(a,name),(b,bn)],list(known.items()),indent+2)
        self.emit(indent,'·')
        def transform(poly,old,nz):
            d=max(0,int(sp.degree(poly,x)))
            new=sp.cancel(a**d*poly.subs(x,-b/a)).expand()
            quot=sp.cancel((a**d*poly-new)/p)
            n=self.name()
            if nz:
                self.emit(indent+2,f'have {n} : {lean(new)} ≠ 0 := by')
                self.emit(indent+4,'intro he')
                self.emit(indent+4,f'apply mul_ne_zero (pow_ne_zero {d} {name}) {old}')
                self.emit(indent+4,f'linear_combination {lean(quot)}*{h}+he')
            else:
                self.emit(indent+2,f'have {n} : {lean(new)} = 0 := by')
                self.emit(indent+4,f'linear_combination {lean(a)}^{d}*{old}-{lean(quot)}*{h}')
            return new,n
        e=[transform(q,k,False) for q,k in rest]
        g=[transform(q,k,True) for q,k in known.items()]+[(a,name)]
        self.close(e,g,indent+2)

def write_case(word,idx,slopes,rows,joins):
    data=equations(slopes,rows,joins)
    if isinstance(data,str):return []
    eq,gs=data
    eq=[sp.cancel(p).as_numer_denom()[0] for p in eq]
    gs=sorted(gs,key=str)
    writer=Writer()
    vs=' '.join(map(str,VARIABLES[:len(slopes[0][1])]))
    name='reduced_'+word+'_'+str(idx)
    writer.lines.append(f'theorem {name} ({vs} : ℂ)')
    eqs=[(p,writer.name()) for p in eq if p!=0]
    guards=[(g,writer.name()) for g in gs]
    for p,h in eqs:writer.emit(4,f'({h} : {lean(p)} = 0)')
    for p,h in guards:writer.emit(4,f'({h} : {lean(p)} ≠ 0)')
    writer.lines[-1]+=' : False := by'
    writer.close(eqs,guards,2)
    writer.lines.append('#print axioms '+name)
    return writer.lines

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('geometry',type=Path);parser.add_argument('out',type=Path)
    args=parser.parse_args()
    lines=['module','','public import Erdos831.Geometry','','@[expose] public section','','namespace Erdos831.LowerFive','set_option maxHeartbeats 4000000','set_option maxRecDepth 8192']
    start=[(1,tuple(int(i==j) for i in range(9))) for j in range(-1,9)]
    for w,details in sorted(json.loads(args.geometry.read_text())['patterns'].items()):
        if w=='0011221220' or all(isinstance(e,str) for e in details):continue
        rs,joins=chord_relations(tuple(map(int,w)))
        for k,(slopes,extra) in enumerate(slope_branches(start,rs)):
            lines.extend(write_case(w,k,slopes,extra,joins))
    lines.append('end Erdos831.LowerFive')
    args.out.write_text('\n'.join(lines)+'\n')
    print(len(lines),'lines;',args.out.stat().st_size,'bytes')

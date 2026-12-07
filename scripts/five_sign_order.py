"""Generate fixed-vertex sign normalization lemmas for the five-point relaxation."""
from itertools import combinations, permutations
from pathlib import Path
import sys

def vertex(i):
    return 'none' if i == 5 else f'(some {i})'

def args(t):
    return ' '.join(map(vertex,t))

def key(t):
    return ''.join(map(str,t))

def raw(t):
    return 'F.o '+args(t)

def odd(t):
    return sum(a>b for i,a in enumerate(t) for b in t[i+1:])%2

def canonical(t):
    return ('¬ ' if odd(t) else '')+raw(sorted(t))

def normalization(t):
    return 'ord'+key(t)

def generate(output):
    lines=['module','','public import Erdos831.BracketConstraints','','public section',
           'open scoped Classical','namespace Erdos831.RankedPlane.Frame','variable (F : Frame)','']
    idx=list(range(6))
    ne='(by decide) '
    for t in sorted(permutations(idx,4),key=lambda t:sum(a>b for i,a in enumerate(t) for b in t[i+1:])):
        if list(t)==sorted(t):continue
        i=next(i for i in range(3) if t[i]>t[i+1])
        u=list(t);u[i],u[i+1]=u[i+1],u[i]
        step=f'F.o_swap_{["first","middle","last"][i]} {args(u)} (F.raw_ne {ne*6})'
        lines += [f'theorem {normalization(t)} : {raw(t)} ↔ {canonical(t)} := by',
                  f'  have step := {step}']
        if u==sorted(u):
            lines+=['  exact step']
        else:
            lines += [f'  have prior := F.{normalization(u)}','  tauto']
    for U in combinations(idx,5):
        for omit in range(5):
            v=U[omit]; rest=[i for i in U if i!=v]
            perm=(v,*rest)
            literals=[('¬ ' if i%2 else '')+raw(U[:i]+U[i+1:]) for i in range(5) if i!=omit]
            neg=['¬ ('+l+')' for l in literals]
            disj=lambda xs:'('+' ∨ '.join('('+x+')' for x in xs)+')'
            lines += [f'theorem circuit{key(U)}_{omit} : {disj(literals)} ∧ {disj(neg)} := by',
                      f'  have H := F.circuit {args(perm)} {ne*4} (F.raw_ne {ne*6})']
            terms=[perm[:i]+perm[i+1:] for i in range(1,5)]
            rules=['F.'+normalization(t) for t in terms if list(t)!=sorted(t)]
            if rules: lines+=['  simp only ['+', '.join(rules+['not_not'])+'] at H']
            lines+=['  tauto']
    for ij in combinations(idx,2):
        a,b,c,d=[i for i in idx if i not in ij]
        ts=[(*ij,x,y) for x,y in [(a,b),(c,d),(a,c),(b,d),(a,d),(b,c)]]
        lits=[f'(({canonical(ts[i])}) ↔ ({canonical(ts[i+1])}))' for i in (0,2,4)]
        lits[1]='¬ '+lits[1]
        lines += [f'theorem gp{key(ij)} : {disj(lits)} ∧ {disj(["¬ ("+l+")" for l in lits])} := by',
                  f'  have H := F.gp {args((*ij,a,b,c,d))} '+' '.join(f'(F.raw_ne {ne*6})' for t in ts)]
        rules=['F.'+normalization(t) for t in ts if list(t)!=sorted(t)]
        if rules:lines+=['  simp only ['+', '.join(rules+['not_not'])+'] at H']
        lines+=['  tauto']
    lines+=['end Erdos831.RankedPlane.Frame']
    output.write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    generate(Path(sys.argv[1]))

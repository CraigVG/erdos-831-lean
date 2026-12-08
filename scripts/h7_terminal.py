"""Emit the denominator-cleared final rank contradiction for the two recorded Gram cases."""
from itertools import combinations_with_replacement,combinations,permutations
from pathlib import Path
import json,sys
import sympy as s
def lean(p):
    return str(p).replace('**','^')
for i,row in enumerate(map(json.loads,Path(sys.argv[1]).read_text().splitlines())):
    if row['method']!='nonzero Gram minor':continue
    x=s.symbols('x0 x1 x2')
    entries={p:s.prod(a**b for a,b in zip(x,v)) for p,v in
             zip(combinations_with_replacement(range(4),2),row['exponent_matrix'],strict=True)}
    A=s.Matrix(4,4,lambda j,k:entries[tuple(sorted((j,k)))])
    det=s.cancel(A.extract(row['rows'],row['cols']).det()).as_numer_denom()[0]
    factors=s.factor_list(det)
    lines=['import Mathlib.Basic.Real.Basic','import Mathlib.Tactic.FieldSimp','import Mathlib.Tactic.Ring','import Mathlib.Tactic.Positivity','import Mathlib.Tactic.Linarith',
           f'theorem terminal{i} (x0 x1 x2 : ℝ) (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2)',
           f'(hz : {lean(det)} = 0)']
    body=[]
    for j,(f,n) in enumerate(factors[1]):
        if all(c>0 for c in s.Poly(f,*x).coeffs()):
            body.append(f'  have n{j} : {lean(f)} ≠ 0 := ne_of_gt (by positivity)')
        else:
            p=next(s.sympify(p) for p in row['principal_minor_numerators'] if s.rem(s.sympify(p),f,*x)==0)
            lines.append(f'(hp{j} : 0 < {lean(p)})')
            body.extend([f'  have n{j} : {lean(f)} ≠ 0 := by', '    intro hf',
                         f'    have he : {lean(p)} = ({lean(f)}) * ({lean(s.cancel(p/f))}) := by ring',
                         f'    rw [hf, zero_mul] at he',f'    exact (ne_of_gt hp{j}) he'])
    prod=' * '.join([f'({factors[0]} : ℝ)']+[f'({lean(f)})^{n}' for f,n in factors[1]])
    body.extend([f'  have he : {prod} = 0 := by calc',f'    _ = {lean(det)} := by ring','    _ = 0 := hz',
                 '  simpa ['+', '.join('n'+str(j) for j in range(len(factors[1])))+'] using he',
                 f'#print axioms terminal{i}'])
    def rat(a):
        num,den=s.cancel(a).as_numer_denom()
        return f'(({lean(num)}) / ({lean(den)}))'
    minor=A.extract(row['rows'],row['cols'])
    terms=[]
    for perm in permutations(range(3)):
        inversions=sum(perm[a]>perm[b] for a,b in combinations(range(3),2))
        terms.append(('-' if inversions%2 else '+')+'('+ ' * '.join(rat(minor[a,b]) for a,b in enumerate(perm))+')')
    determinant=' '.join(terms).lstrip('+')
    j,k=next((j,k) for (j,k),text in zip(combinations(range(4),2),row['principal_minor_numerators'])
             if s.sympify(text)==p)
    principal=A[j,j]*A[k,k]-A[j,k]**2
    rawp=f'{rat(A[j,j])} * {rat(A[k,k])} - {rat(A[j,k])}^2'
    den=s.cancel(minor.det()).as_numer_denom()[1]
    factor=s.cancel(p/principal)
    assert s.denom(factor)==1
    lines2=[f'theorem gram{i} (x0 x1 x2 : ℝ) (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2)',
            f'(rankTwo : {determinant} = 0) (principalPos : 0 < {rawp}) : False := by',
            f'  apply terminal{i} x0 x1 x2 h0 h1 h2',
            f'  · have e : {lean(det)} = ({determinant}) * ({lean(den)}) := by',
            '      field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2] <;> ring',
            '    simpa only [rankTwo, zero_mul] using e',
            f'  · have e : {lean(p)} = ({rawp}) * ({lean(factor)}) := by',
            '      field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2] <;> ring',
            '    rw [e]', '    exact mul_pos principalPos (by positivity)',f'#print axioms gram{i}']
    body.extend(lines2)
    Path(f'H7Terminal{i}.lean').write_text('\n'.join(lines+[' : False := by']+body)+'\n')

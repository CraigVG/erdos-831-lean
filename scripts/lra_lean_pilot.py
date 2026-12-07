"""Translate one archived QF_LRA query into a Lean-SMT reconstruction test."""
import sys
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
import z3
from angles import formula

word,order=sys.argv[1:3]
rows=formula(5,word,order).assertions()
vars={}
@lru_cache(None)
def write(t):
    if z3.is_rational_value(t):
        v=Fraction(t.numerator_as_long(),t.denominator_as_long())
        return '('+str(v).replace('/',' / ')+' : ℝ)'
    if z3.is_int_value(t):
        return '('+str(t.as_long())+' : ℤ)'
    if z3.is_true(t):return 'True'
    if z3.is_false(t):return 'False'
    k=t.decl().kind()
    if k==z3.Z3_OP_UNINTERPRETED and t.num_args()==0:
        n='v_'+str(t.decl().name())
        vars[n]=('Prop' if t.sort()==z3.BoolSort() else 'ℝ')
        return n
    args=[write(a) for a in t.children()]
    if k==z3.Z3_OP_ITE:return '(if '+args[0]+' then '+args[1]+' else '+args[2]+')'
    if k==z3.Z3_OP_NOT:return '(¬ '+args[0]+')'
    if k==z3.Z3_OP_UMINUS:return '(-'+args[0]+')'
    if k==z3.Z3_OP_TO_REAL:return '(('+args[0]+'):ℝ)'
    if k==z3.Z3_OP_DISTINCT:
        return '('+' ∧ '.join('('+a+' ≠ '+b+')' for i,a in enumerate(args) for b in args[i+1:])+')'
    ops={z3.Z3_OP_AND:'∧', z3.Z3_OP_OR:'∨',z3.Z3_OP_IMPLIES:'→', z3.Z3_OP_EQ:'=',
         z3.Z3_OP_ADD:'+',z3.Z3_OP_SUB:'-',z3.Z3_OP_MUL:'*',z3.Z3_OP_DIV:'/',
         z3.Z3_OP_LE:'≤',z3.Z3_OP_GE:'≥',z3.Z3_OP_LT:'<',z3.Z3_OP_GT:'>'}
    if k==z3.Z3_OP_EQ and t.children()[0].sort()==z3.BoolSort():return '('+' ↔ '.join(args)+')'
    return '('+(' '+ops[k]+' ').join(args)+')'

hypotheses=[write(t) for t in rows]
lines=['import Smt','import Smt.Real','open scoped Classical','set_option maxRecDepth 32768','set_option maxHeartbeats 16000000',
       'namespace Erdos831.Probe','theorem query_'+word+'_'+order]
for typ in ('Prop','ℝ'):
    names=[n for n,t in sorted(vars.items()) if t==typ]
    if names:lines.append('    ('+' '.join(names)+' : '+typ+')')
for i,h in enumerate(hypotheses):lines.append(f'    (h{i} : {h})')
lines[-1]+=' : False := by'
lines+=['  smt [*]','#print axioms query_'+word+'_'+order,'end Erdos831.Probe']
Path(sys.argv[3]).write_text('\n'.join(lines)+'\n')
print('variables',len(vars),'assertions',len(hypotheses))

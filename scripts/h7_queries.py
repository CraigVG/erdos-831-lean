"""Generate Lean probes from archived constraints. External solver selects premises only."""
import concurrent.futures
from functools import lru_cache
import json
from pathlib import Path
import sys
import z3
from indep_smt import build_indep_z3
from verify_stage1_all104364 import HEADER, build_mask_assertions

def generate(task):
    name,w,m = task
    if name.startswith(('M','U')):
        tag, assertions = build_mask_assertions(w,m)
        assert tag == 'solve'
        rows = list(z3.parse_smt2_string(HEADER+'\n'.join(assertions)))
    elif name.startswith('S'):
        order, masks = m
        solver, _, ccw, inc = build_indep_z3(5,w,order)
        bits = [ccw[k] for k in sorted(ccw)] + [inc[k] for k in sorted(inc)]
        for mask in masks:
            solver.add(z3.Or(*[z3.Not(b) if mask>>i&1 else b for i,b in enumerate(bits)]))
        rows = list(solver.assertions())
    else:
        fixed = None
        if m != '*':
            uh,ul,vh,vl = map(lambda x:int(x,16),m.split(','))
            fixed = (uh<<64|ul,vh<<64|vl)
        rows = list(build_indep_z3(7,w,''.join(sorted(set(w))),fixed)[0].assertions())
    s = z3.Solver()
    s.set(timeout=90000)
    for i,row in enumerate(rows):
        s.assert_and_track(row,'track_'+str(i))
    verdict=s.check()
    if verdict != z3.unsat:
        return [name,str(verdict),len(rows),0]
    ids=sorted(int(str(t)[6:]) for t in s.unsat_core())
    if name.startswith('U'):
        ids=list(range(len(rows)))
    variables={}
    @lru_cache(None)
    def lean(t):
        if z3.is_rational_value(t):
            return f'({t.numerator_as_long()} / {t.denominator_as_long()} : ℝ)'
        if z3.is_int_value(t): return str(t.as_long())
        if z3.is_true(t): return 'True'
        if z3.is_false(t): return 'False'
        k=t.decl().kind()
        if k==z3.Z3_OP_UNINTERPRETED:
            n='v_'+str(t)
            variables[n]='Prop' if z3.is_bool(t) else 'ℝ'
            return n
        a=[lean(x) for x in t.children()]
        if k==z3.Z3_OP_ITE: return f'(if {a[0]} then {a[1]} else {a[2]})'
        if k==z3.Z3_OP_NOT: return '(¬ '+a[0]+')'
        if k==z3.Z3_OP_UMINUS: return '(-'+a[0]+')'
        if k==z3.Z3_OP_TO_REAL: return '('+a[0]+' : ℝ)'
        if k==z3.Z3_OP_DISTINCT:
            return '('+' ∧ '.join(f'({x} ≠ {y})' for i,x in enumerate(a) for y in a[i+1:])+')'
        ops={z3.Z3_OP_AND:'∧',z3.Z3_OP_OR:'∨',z3.Z3_OP_IMPLIES:'→',z3.Z3_OP_EQ:'↔' if z3.is_bool(t.arg(0)) else '=',
             z3.Z3_OP_ADD:'+',z3.Z3_OP_SUB:'-',z3.Z3_OP_MUL:'*',z3.Z3_OP_DIV:'/',
             z3.Z3_OP_LE:'≤',z3.Z3_OP_GE:'≥',z3.Z3_OP_LT:'<',z3.Z3_OP_GT:'>'}
        return '('+(' '+ops[k]+' ').join(a)+')'
    hyps=[f'(h{i} : {lean(rows[i])})' for i in ids]
    args=[f'({" ".join(sorted(n for n,t in variables.items() if t==typ))} : {typ})'
          for typ in ('Prop','ℝ') if typ in variables.values()]
    Path(name+'.lean').write_text('\n'.join(['import EqualitySum','open scoped Classical',
        'enableEqualitySumReconstruction','set_option maxRecDepth 65536','set_option maxHeartbeats 16000000',
        'theorem '+name,*args,*hyps,' : False := by smt [*]','#print axioms '+name])+'\n')
    return [name,'generated',len(rows),len(ids)]

if __name__=='__main__':
    sample=json.loads(Path(sys.argv[1]).read_text())
    tasks=[(f'M{i}',w,m) for i,(w,m) in enumerate(sample['mask'])]
    tasks += [(f'U{i}',w,m) for i,(w,m) in enumerate(sample['mask'])]
    tasks += [(f'F{i}_{j}',w,m) for i,(w,ms) in enumerate(sample['full']) for j,m in enumerate(ms)]
    with concurrent.futures.ProcessPoolExecutor(12) as pool:
        for row in pool.map(generate,tasks): print(json.dumps(row),flush=True)

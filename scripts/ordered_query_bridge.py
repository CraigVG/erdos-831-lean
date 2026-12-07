"""Instantiate archived five-vertex LRA assertions with actual geometric quantities.

Run with the preprint's six-seven directory on PYTHONPATH. The generated theorem
takes the unsatisfiability proof separately; Lean typechecks every assertion it
supplies to that proof. Unknown input shapes abort generation.
"""
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import inspect
import sys
import z3
from angles import formula
from five_sign_order import args, key, normalization

def term(expr):
    if z3.is_rational_value(expr):
        v=Fraction(expr.numerator_as_long(),expr.denominator_as_long())
        return '('+str(v).replace('/',' / ')+' : ℝ)'
    if z3.is_true(expr):return 'True'
    if z3.is_false(expr):return 'False'
    k=expr.decl().kind()
    if k==z3.Z3_OP_UNINTERPRETED and not expr.num_args():return 'v_'+str(expr.decl().name())
    xs=[term(child) for child in expr.children()]
    if k==z3.Z3_OP_ITE:return f'(if {xs[0]} then {xs[1]} else {xs[2]})'
    if k==z3.Z3_OP_NOT:return '(¬ '+xs[0]+')'
    if k==z3.Z3_OP_DISTINCT:
        return '('+' ∧ '.join(f'({a} ≠ {b})' for a,b in combinations(xs,2))+')'
    op={z3.Z3_OP_AND:'∧',z3.Z3_OP_OR:'∨',z3.Z3_OP_EQ:'=',z3.Z3_OP_ADD:'+',
        z3.Z3_OP_SUB:'-',z3.Z3_OP_MUL:'*',z3.Z3_OP_LE:'≤',z3.Z3_OP_GE:'≥',
        z3.Z3_OP_LT:'<',z3.Z3_OP_GT:'>'}[k]
    if k==z3.Z3_OP_EQ and z3.is_bool(expr.arg(0)):op='↔'
    return '('+(' '+op+' ').join(xs)+')'

def recorded(word,order):
    events=[]
    orig=z3.Solver.add
    def add(s,*args):
        f=inspect.currentframe().f_back
        where=(Path(f.f_code.co_filename).stem,f.f_lineno)
        for n,value in enumerate(args):
            events.append((value,where,dict(f.f_locals),n))
        return orig(s,*args)
    try:
        z3.Solver.add=add
        actual=formula(5,word,order).assertions()
    finally:
        z3.Solver.add=orig
    if [a.sexpr() for a in actual]!=[e[0].sexpr() for e in events]:
        raise ValueError('The assertion trace differs from the solver input')
    return events

def spin(t):
    return 'h'+key(t)

def generate(word,order,output):
    events=recorded(word,order)
    triples=list(combinations(range(5),3))
    code={t:order.index(c) for t,c in zip(triples,word)}
    def occurrence(edge,c):
        return next(t for t,r in code.items() if set(edge)<=set(t) and r==order.index(c))
    def hit(edge,c):
        t=occurrence(edge,c)
        return spin((*edge,next(v for v in t if v not in edge)))
    def ids(t):return ' '.join(map(str,t))
    symbols=set()
    def walk(t):
        if t.decl().kind()==z3.Z3_OP_UNINTERPRETED and not t.num_args():
            symbols.add((str(t.decl().name()),z3.is_bool(t)))
        for c in t.children():walk(c)
    for t,*_ in events:walk(t)
    symbols=sorted(symbols,key=lambda x:(not x[1],x[0]))
    def value(n):
        digits=list(map(int,n[1:].replace('_','')))
        if n[0]=='a':digits[-1]=order.index(n[-1])
        if n[0]=='r':digits=[order.index(n[1])]
        if n[0]=='o':return 'F.o '+args(digits)
        return 'F.'+{'d':'d','a':'alpha','r':'r','t':'theta'}[n[0]]+' '+ids(digits)
    def sim(proof,ds=(),ts=(),os=(),cc=()):
        rules=[f'F.d_symm {a} {b}' for a,b in ds if a>b]+[
            f'F.theta_symm {i} {a} {b}' for i,a,b in ts if a>b]
        rules += [f'F.at_infinity (i := {i}) (j := {a}) (k := {b}) (by decide) (by decide) (by decide)' for i,a,b in cc]
        rules += ['F.'+normalization(t) for t in [*os,*[(*t,5) for t in cc]] if list(t)!=sorted(t)]
        rules=list(dict.fromkeys(rules))
        return ('simpa only ['+', '.join(rules+['not_not'])+'] using '+proof if rules else 'exact '+proof)
    lines=['module','','public import Erdos831.FiveSignOrder','','public section',
           'open scoped Classical','set_option maxHeartbeats 4000000','set_option maxRecDepth 8192','namespace Erdos831.RankedPlane','',
           f'theorem eliminate_{word}_{order} (F : Frame)']
    for t,c in code.items():lines.append(f'    ({spin(t)} : F.Hits {ids(t)} {c})')
    lines.append('    (exclude : ∀')
    for flag,typ in ((True,'Prop'),(False,'ℝ')):
        lines.append('      ('+' '.join('v_'+n for n,k in symbols if k==flag)+' : '+typ+')')
    lines[-1]+=','
    for e,*_ in events:lines.append('      '+term(e)+' →')
    lines+=['      False) : False := by']
    for t,c in code.items():
        done={t}; queue=[t]
        while queue:
            x,y,z=queue.pop(0)
            for a,part in [((y,x,z),1),((x,z,y),2)]:
                if a in done:continue
                lines.append(f'  have {spin(a)} := (F.hits_perm {spin((x,y,z))}).{part}')
                done.add(a);queue.append(a)
    lines.append('  apply exclude '+' '.join('('+value(n)+')' for n,_ in symbols))
    for expr,(src,line),env,offset in events:
        get=lambda *ks:tuple(env[k] for k in ks)
        if src=='signs':
            if line==19:proof='exact (F.at_infinity (by decide) (by decide) (by decide)).mp F.ccw012'
            elif line==26:
                U,circuit,four=get('U','circuit','four')
                omit=next(i for i,x in enumerate(circuit) if all(not x.eq(y) for y in four))
                proof=f'exact (F.circuit{key(U)}_{omit}).{offset+1}'
            elif line==31:
                ij=env['ij']
                proof=f'simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp{key(ij)}).{offset+1}'
            elif line==34:
                i,j=map(int,str(env['v'])[1:])
                proof=f'exact F.d_pos (i := {i}) (j := {j}) (by decide)'
            elif line==35:proof='exact F.d01'
            elif line==37:
                ranks=[order.index(c) for c in sorted(set(word))]
                terms=[f'F.r_increasing.injective.ne (by decide : ({i} : Fin 4) ≠ {j})' for i,j in combinations(ranks,2)]
                proof='exact ⟨'+', '.join(terms)+'⟩'
            elif line==39:
                t,a,b=get('t','a','b');k=next(i for i in t if i not in (a,b))
                proof='exact F.chord '+spin((a,b,k))
            elif line==52:
                i,j,k,l=get('i','j','k','l')
                p='(F.incircle '+'(by decide) '*6+spin((i,j,k))+' '+spin((i,j,l))+' (by decide))'
                proof=sim(p,ds=[(i,k),(j,k),(i,j)],os=[(i,j,k,l)],cc=[(i,j,l)])
            else:raise ValueError((src,line))
        elif src=='angles':
            if line==11:proof='exact F.r_increasing (by decide)'
            elif line==24:
                i,j,k=env['tri']
                proof=f'have H := Erdos831.ArcGeometry.triangle_sum (F.p {i}) (F.p {j}) (F.p {k}) (F.p.injective.ne (by decide))\n'
                proof+=f'    change F.theta {j} {i} {k} + F.theta {k} {j} {i} + F.theta {i} {k} {j} = 1 at H\n'
                proof+=f'    rw [F.theta_symm {k} {j} {i}, F.theta_symm {i} {k} {j}] at H\n    linarith only [H]'
            elif line==28:
                j,k,rad=get('j','k','rad')
                proof=f'exact (F.alpha_range (i := {j}) (j := {k}) (by decide) {order.index(rad)}).{offset+1}'
            elif line==30:
                i,j,k=get('i','j','k');p='(F.opposite (by decide) (by decide) (by decide) '+spin((j,k,i))+')'
                proof=sim(p,ds=[(j,i),(k,i)])
            elif line in (35,36):
                i,a,b,c=get('i','a','b','c')
                turns=[(i,a,b),(i,b,c),(i,c,a)]
                proof=sim(f'(F.pencil (i := {i}) (j := {a}) (k := {b}) (l := {c}) '+'(by decide) '*6+')',ts=turns,cc=turns)
            elif line==40:
                e,c,d=get('e','c','d')
                short,long=sorted((c,d),key=order.index)
                proof='exact F.rank_angle_order (by decide) (by decide) '+hit(e,short)
            elif line==42:
                e,f,c=get('e','f','c')
                proof=f'exact (F.same_radius_order {hit(f,c)} {hit(e,c)}).1' if offset==0 else f'exact (F.same_radius_order {hit(e,c)} {hit(f,c)}).2'
            elif line==47:
                e,f,c,d=get('e','f','c','d')
                h=f'(by decide : ({order.index(c)} : Fin 4) < {order.index(d)})'
                proof=f'exact ⟨(F.crossed_order {h} {hit(f,c)} {hit(e,c)}).1, (F.crossed_order {h} {hit(e,c)} {hit(f,c)}).2⟩'
            else:raise ValueError((src,line))
        else:raise ValueError(src)
        lines.append('  · '+proof)
    lines += [f'#print axioms eliminate_{word}_{order}','end Erdos831.RankedPlane']
    output.write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    generate(sys.argv[1],sys.argv[2],Path(sys.argv[3]))

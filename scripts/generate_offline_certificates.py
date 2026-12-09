#!/usr/bin/env python3
"""Regenerate pure-Lean replay input from the pinned six-point source.

Generation only: pip install cvc5==1.3.2 z3-solver==4.15.4.0.
No solver or Python is invoked by the submitted Lake project. Each certificate
is checked by Lean against the selected original geometry assertions.
"""
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import argparse
import json
import re
import subprocess
import sys
import time
import cvc5
from offline_lra_formula import formula

BASE = '45f545782db3e7bc333571295193719df79e6909'
ENUMS = json.loads(Path(__file__).with_name('offline_enums.json').read_text())
CODES = {k: {s: i for i, s in enumerate(v)} for k, v in ENUMS.items()}
OPTIONS = {'dag-thresh':'0', 'simplification':'none', 'enum-inst':'true',
    'enum-inst-interleave':'true', 'cegqi-midpoint':'true', 'produce-models':'true',
    'produce-unsat-cores':'true', 'proof-elim-subtypes':'true',
    'proof-granularity':'dsl-rewrite', 'proof-chain-m-res':'false',
    'produce-proofs':'true', 'tlimit-per':'120000'}

class Encoder:
    def __init__(self): self.data=bytearray()
    def nat(self,n):
        if not 0 <= n < 2**63: raise ValueError(f'unsupported integer {n}')
        while n >= 128:
            self.data.append((n & 127) | 128); n >>= 7
        self.data.append(n)
    def signed(self,n): self.nat(2*n if n >= 0 else -2*n-1)
    def string(self,s):
        b=s.encode('utf-8'); self.nat(len(b)); self.data.extend(b)
    def code(self,enum,value): self.nat(CODES[enum][value.name])
    def refs(self,xs,base=None):
        self.nat(len(xs))
        for x in xs: self.nat(x if base is None else base-x)


def solver_dag(word,order):
    """Return a serialized derivation of False with only its free assumptions."""
    query=formula(5,word,order).to_smt2().replace('(check-sat)','')
    tm=cvc5.TermManager(); solver=cvc5.Solver(tm)
    for k,v in OPTIONS.items(): solver.setOption(k,v)
    solver.setLogic('ALL')
    parser=cvc5.InputParser(solver)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6,query,'six-point')
    sm=parser.getSymbolManager()
    while True:
        cmd=parser.nextCommand()
        if cmd.isNull(): break
        cmd.invoke(solver,sm)
    assertions=solver.getAssertions()
    result=solver.checkSat()
    if not result.isUnsat(): raise ValueError(f'not unsat: {result}')
    root=solver.getProof()[0]
    if root.getRule()!=cvc5.ProofRule.SCOPE or root.getArguments() or len(root.getChildren())!=1:
        raise ValueError('unexpected outer scope')
    scope=root.getChildren()[0]
    if scope.getRule()!=cvc5.ProofRule.SCOPE or len(scope.getChildren())!=1:
        raise ValueError('unexpected assertion scope')
    if list(scope.getArguments())!=list(assertions): raise ValueError('assertion order changed')
    body=scope.getChildren()[0]
    if not body.getResult().isBooleanValue() or body.getResult().getBooleanValue():
        raise ValueError('proof does not conclude false')
    terms=[]; term_ids={}; proofs=[]; proof_ids={}; dependencies=[]
    def term(t):
        tid=t.getId()
        if tid in term_ids: return term_ids[tid]
        k=t.getKind(); s=t.getSort().getKind(); cs=[term(c) for c in t]
        extra=None
        if k in (cvc5.Kind.CONSTANT,cvc5.Kind.VARIABLE): extra=t.getSymbol()
        elif k==cvc5.Kind.CONST_BOOLEAN: extra=t.getBooleanValue()
        elif k==cvc5.Kind.CONST_INTEGER: extra=int(t.getIntegerValue())
        elif k==cvc5.Kind.CONST_RATIONAL: extra=Fraction(t.getRealValue())
        elif k==cvc5.Kind.SKOLEM: extra=(t.getSkolemId(),[term(x) for x in t.getSkolemIndices()])
        elif k.name.startswith('CONST_'): raise ValueError(f'unsupported constant: {k}')
        i=len(terms); term_ids[tid]=i; terms.append((k,s,cs,extra)); return i
    def proof(p):
        if p in proof_ids: return proof_ids[p]
        rule=p.getRule(); children=[proof(c) for c in p.getChildren()]
        args=[term(t) for t in p.getArguments()]; rt=term(p.getResult())
        rw=p.getRewriteRule() if rule in (cvc5.ProofRule.DSL_REWRITE,cvc5.ProofRule.THEORY_REWRITE) else None
        deps=set().union(*(dependencies[c] for c in children))
        if rule==cvc5.ProofRule.ASSUME: deps.add(args[0])
        elif rule==cvc5.ProofRule.SCOPE: deps.difference_update(args)
        i=len(proofs); proof_ids[p]=i; proofs.append((rule,rt,args,children,rw)); dependencies.append(deps); return i
    sys.setrecursionlimit(100000)
    root_id=proof(body)
    deps=dependencies[root_id]
    # A repeated assertion may have one term ID; its first occurrence suffices.
    selected=[]; assumptions=[]; supplied=set()
    for i,a in enumerate(assertions):
        t=term_ids.get(a.getId())
        if t in deps and t not in supplied:
            selected.append(i); assumptions.append(t); supplied.add(t)
    if supplied!=deps: raise ValueError('undischarged local assumptions')
    enc=Encoder(); enc.nat(83101); enc.nat(len(terms)); enc.nat(len(proofs))
    for i,(k,s,cs,extra) in enumerate(terms):
        enc.code('Kind',k);enc.code('SortKind',s);enc.refs(cs,i)
        if k in (cvc5.Kind.CONSTANT,cvc5.Kind.VARIABLE): enc.string(extra)
        elif k==cvc5.Kind.CONST_BOOLEAN: enc.nat(int(extra))
        elif k==cvc5.Kind.CONST_INTEGER: enc.signed(extra)
        elif k==cvc5.Kind.CONST_RATIONAL: enc.signed(extra.numerator);enc.nat(extra.denominator)
        elif k==cvc5.Kind.SKOLEM: enc.code('SkolemId',extra[0]);enc.refs(extra[1],i)
    for i,(rule,rt,args,ch,rw) in enumerate(proofs):
        enc.code('ProofRule',rule);enc.nat(rt);enc.refs(args);enc.refs(ch,i)
        if rw is not None: enc.code('ProofRewriteRule',rw)
    enc.refs(assumptions)
    return bytes(enc.data),selected,len(assertions),len(terms),len(proofs)


def rewrite_source(source, word, order, chosen, assertion_count, data):
    """Retain the exact input binders and the matching original geometry proofs."""
    head,rest=source.split('    (exclude : ∀\n',1)
    typ,body=rest.split('      False) : False := by\n',1)
    orig=typ.splitlines()
    binder_lines=orig[:2]
    clauses=orig[2:]
    if len(clauses)!=assertion_count or any(not s.endswith(' →') for s in clauses):
        raise ValueError('constraint source no longer matches generator')
    pre,body=body.split('  apply exclude ',1)
    apply_args,body=body.split('\n',1)
    body,suffix=body.split(f'#print axioms eliminate_{word}_{order}',1)
    # Every original assertion starts a top-level bullet; continuation lines stay with it.
    chunks=re.split(r'(?m)(?=^  · )',body)
    if chunks[0] or len(chunks)-1!=assertion_count:
        raise ValueError('geometry bullets no longer match assertions')
    bullets=chunks[1:]
    head=re.sub(r'^public import Smt(?:\.Real)?\n','',head,flags=re.M)
    head=re.sub(r'^public import SixReplay\.EqualitySum\n','',head,flags=re.M)
    head=head.replace('module\n','module\n\npublic import SixReplay.OfflineCertificate\npublic meta import SixReplay.OfflineCertificate\n',1)
    head=head.replace('set_option maxRecDepth 8192','set_option maxRecDepth 32768\nset_option linter.unusedVariables false')
    marker=f'theorem eliminate_{word}_{order}'
    header,eliminate=head.split(marker,1)
    n=sum(order.index(c)*4**i for i,c in enumerate(word))
    hex_data=data.hex()
    chunks=',\n'.join('    "'+hex_data[i:i+160]+'"' for i in range(0,len(hex_data),160))
    return (header+'set_option maxHeartbeats 16000000 in\nprivate theorem arithmetic : ∀\n'+
      '\n'.join(binder_lines+[f'      (cert_h{j} : {clauses[i].strip()[:-2].strip()}) →' for j,i in enumerate(chosen)])+'\n      False := by\n  intros\n  replay_certificate [\n'+chunks+'\n  ]\n\n'+
      marker+eliminate.rstrip()+' : False := by\n'+pre+'  apply arithmetic '+apply_args+'\n'+
      ''.join(bullets[i] for i in chosen)+
      f'\ntheorem excluded_{word}_{order} : Excluded {n} := by\n  intro F h\n  exact eliminate_{word}_{order} F '+
      ' '.join(f'(h {i})' for i in range(10))+
      f'\n\n#print axioms excluded_{word}_{order}\nend Erdos831.RankedPlane\n')


def generate(job):
    path,base=job
    start=time.monotonic()
    word,order=path.stem[1:].split('_')
    orig=subprocess.check_output(['git','show',f'{base}:{path.as_posix()}']).decode()
    data,selected,total,nt,np=solver_dag(word,order)
    new=rewrite_source(orig,word,order,selected,total,data)
    # Embedded data is part of the Lean source, so Lake hashes it too.
    path.write_text(new)
    return dict(case=path.stem,inputs=total,used=len(selected),terms=nt,proofs=np,
      certificate_bytes=len(data),source_bytes=len(new.encode()),seconds=round(time.monotonic()-start,3))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--base',default=BASE);p.add_argument('--workers',type=int,default=1)
    p.add_argument('--case',action='append',help='Restrict generation to exact case stem(s)')
    args=p.parse_args()
    if cvc5.__version__!='1.3.2': raise SystemExit('cvc5 pin mismatch')
    paths=sorted(Path('Replay/SixReplay').glob('C*.lean'))
    if args.case:
        paths=[x for x in paths if x.stem in args.case]
        if len(paths)!=len(set(args.case)): raise SystemExit('missing requested cases')
    elif len(paths)!=2330: raise SystemExit('original six-point case count mismatch')
    if args.workers==1:
        for path in paths: print(json.dumps(generate((path,args.base))),flush=True)
    else:
        with ProcessPoolExecutor(args.workers) as pool:
            for r in pool.map(generate,[(path,args.base) for path in paths]):
                print(json.dumps(r),flush=True)

if __name__=='__main__': main()

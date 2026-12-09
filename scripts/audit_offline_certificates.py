from pathlib import Path
import json,re,collections,sys
root=Path(sys.argv[1]); E=json.loads((root/'scripts/offline_enums.json').read_text());cnt={k:collections.Counter() for k in E};unknown=collections.Counter();sizes=[]
for p in sorted((root/'Replay/SixReplay').glob('C*.lean')):
 s=p.read_text(); encoded=s.split('  replay_certificate [\n',1)[1].split('\n  ]',1)[0];b=bytes.fromhex(''.join(re.findall(r'"([0-9a-f]+)"',encoded))); pos=0
 def n():
  global pos
  x=0;shift=0
  while True:
   byte=b[pos];pos+=1;x|=(byte&127)<<shift
   if byte<128:return x
   shift+=7
 def refs(bound,back=False):
  for _ in range(n()):
   x=n();assert (0<x<=bound) if back else (x<bound)
 def e(k):
  v=E[k][n()];cnt[k][v]+=1;return v
 assert n()==83101; nt=n();np=n();
 for i in range(nt):
  k=e('Kind');e('SortKind');refs(i,True)
  if k in ('CONSTANT','VARIABLE'):L=n();pos+=L
  elif k in ('CONST_BOOLEAN','CONST_INTEGER'):n()
  elif k=='CONST_RATIONAL':n();n()
  elif k=='SKOLEM':e('SkolemId');refs(i,True)
 for i in range(np):
  r=e('ProofRule');assert n()<nt;refs(nt);refs(i,True)
  if r in ('DSL_REWRITE','THEORY_REWRITE'):e('ProofRewriteRule')
 before=pos; refs(nt);assert pos==len(b),(p,pos,len(b));sizes.append((len(b),len(s.encode()),s.count('\n')))
print('cases',len(sizes));print('max physical lines',max(x[2] for x in sizes));print('total certificate bytes',sum(x[0] for x in sizes));print('total case source bytes',sum(x[1] for x in sizes))
for k,c in cnt.items(): print(k, len(c), json.dumps(dict(c.most_common())))

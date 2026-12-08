"""Extract transported local sign tables; compare their exhaustive Lean join to the archived decision."""
import gzip,json,random,subprocess,sys
from pathlib import Path
root=Path(sys.argv[1])
sample=json.loads(Path(sys.argv[2]).read_text())
wanted=[w for w,_ in sample['mask'][:12]]
known={}
with gzip.open(root/'six-seven/evidence/seven-decisions.tsv.gz','rt') as f:
    for l in f:
        w,*ms=l.split('\t')[1].split()
        known[w]=ms
neg=sorted(set(Path('seed-words.txt').read_text().split())-known.keys())
wanted+=random.Random(83107).sample(neg,12)
s=(root/'six-seven/orientation_join.cpp').read_text()
target='refs[i]=it->second;if(refs[i].count==0)return false;if(refs[i].count>0)todo|=1u<<i;'
assert s.count(target)==1
s=s.replace(target,'''auto r=it->second;
    if(r.count < 0)continue;
    auto emit=[](Wide v){std::cout << uint64_t(v>>64) << "," << uint64_t(v);};
    std::cout<<w<<" "; emit(five[i].fields);
    for(int j=0;j<r.count;++j){std::cout<<" ";emit(five[i].spread[all_masks[r.offset+j]]);}
    std::cout<<"\\n";''').replace('solutions.clear();extend(1,1,todo);return !solutions.empty();','return false;')
Path('sign-export.cpp').write_text(s)
Path('join-input.txt').write_text('\n'.join(wanted)+'\n')
subprocess.run(['g++','-std=c++17','-O3','-fopenmp','sign-export.cpp','-o','sign-export'],check=True)
subprocess.run([sys.executable,str(root/'six-seven/orientation_inputs.py'),str(root/'six-seven/evidence/oriented-certified.jsonl.gz'),'signs.txt'],check=True)
out=subprocess.check_output(['./sign-export','signs.txt','join-input.txt'],text=True)
def wide(x):
    h,l=map(int,x.split(','))
    return h<<64|l
tables={w:[] for w in wanted}
for line in out.splitlines():
    w,u,*vs=line.split()
    tables[w].append((wide(u),list(map(wide,vs))))
lines=['import Std','set_option maxHeartbeats 0','set_option maxRecDepth 65536','abbrev M := Nat × Nat',
       'def step (xs : List M) (r : Nat × List Nat) := (xs.flatMap fun (u,v) => r.2.filterMap fun s =>',
       '  if ((s ^^^ v) &&& u &&& r.1) == 0 then some (u ||| r.1, v ||| s) else none).eraseDups',
       'def check (rs : List (Nat × List Nat)) (expected : List M) := let found := rs.foldl step [(1,1)]; found.all expected.contains && expected.all found.contains']
for i,w in enumerate(wanted):
    pairs=[]
    for mask in known.get(w,[]):
        a,b,c,d=[int(x,16) for x in mask.split(',')]
        pairs.append((a<<64|b,c<<64|d))
    rows=sorted(tables[w],key=lambda t:len(t[1]))
    lines.append(f'theorem join{i} : check {rows} {sorted(pairs)} = true := by decide +kernel')
lines.append('#print axioms join23')
Path('H7Join.lean').write_text('\n'.join(lines)+'\n')

"""Export exact local transition tables from the native trie and time small kernel DFS shards."""
import json,subprocess,sys
from itertools import combinations,product
from pathlib import Path
root=Path(sys.argv[1])
sample=json.loads(Path(sys.argv[2]).read_text())
source=(root/'independent/verify_seven_enum.cpp').read_text()
needle='    std::atomic<long long> tot_r6'
assert source.count(needle)==1
# Each input is a colex five-point prefix, with the sentinel digit 1 as in the archive.
source=source[:source.index(needle)]+'''
    uint32_t key;
    while (std::cin >> key) std::cout << int(trie[key]) << "\\n";
    return 0;
}
'''
Path('trie-export.cpp').write_text(source)
subprocess.run(['g++','-std=c++17','-O3','-fopenmp','trie-export.cpp','-o','trie-export'],check=True)
lex=list(combinations(range(7),3))
co=sorted(lex,key=lambda t:t[::-1])
subsets=[set(v) for v in combinations(range(7),5)]
cases={}
keys=set()
for depth in (20,24,28,32):
    for i,(word,_) in enumerate(sample['mask'][:8]):
        w=[int(word[lex.index(t)]) for t in co]
        levels=[]
        for k in range(min(4,35-depth)):
            checks=[]
            for five in subsets:
                if not set(co[depth+k])<=five: continue
                base=1
                for t,c in zip(co[:depth],w):
                    if set(t)<=five: base=7*base+c
                pos=[j for j in range(k+1) if set(co[depth+j])<=five]
                offset=base*7**len(pos)
                keys.update(range(offset,offset+7**len(pos)))
                checks.append((pos,offset))
            levels.append(checks)
        cases[depth,i]=levels
ordered=sorted(keys)
p=subprocess.run(['./trie-export','7','ranked.txt','unused'],input=''.join(f'{k}\n' for k in ordered),
                 text=True,capture_output=True,check=True)
valid=dict(zip(ordered,map(int,p.stdout.split()),strict=True))
for depth in (20,24,28,32):
    lines=['import Std','set_option maxHeartbeats 0','set_option maxRecDepth 65536',
           'abbrev Rule := List Nat × Nat',
           'def ok (w : List Nat) (r : Rule) := r.2.testBit (r.1.foldl (fun a j => 7*a+w[j]!) 0)',
           'def walk (w : List Nat) : List (List Rule) → Nat',
           '  | [] => 1',
           '  | rs :: rest => ((List.range 7).map fun c => let v := w ++ [c]; if rs.all (ok v) then walk v rest else 0).sum']
    packed=["import Std","set_option maxHeartbeats 0","set_option maxRecDepth 65536",
        "def fill (n : Nat) := 2^n-1",
        "def expand : Nat → Nat → Nat → Nat → Nat",
        "  | 0, _, _, bits => bits % 2",
        "  | n+1, pos, span, bits =>",
        "    let width := 7^n",
        "    if pos.testBit n then",
        "      let chunk := span/7",
        "      (List.range 7).foldl (fun acc c => acc ||| ((expand n pos chunk ((bits >>> (c*chunk)) % (2^chunk))) <<< (c*width))) 0",
        "    else (expand n pos span bits) * (fill (7*width) / fill width)",
        "def bitmap (n : Nat) (rs : List (Nat × Nat × Nat)) := rs.foldl (fun a r => a &&& expand n r.1 r.2.1 r.2.2) (fill (7^n))"]
    for i in range(8):
        levels=cases[depth,i]
        tables=[[(pos,sum(valid[offset+j]<<j for j in range(7**len(pos)))) for pos,offset in checks]
                for checks in levels]
        live=[()]
        visits=0
        for checks in levels:
            visits+=len(live)
            def test(v,pos,offset):
                key=0
                for j in pos: key=7*key+v[j]
                return valid[offset+key]
            live=[v+(c,) for v in live for c in range(7) if all(test(v+(c,),pos,off) for pos,off in checks)]
        print(depth,i,visits,len(live))
        rules=[(sum(1<<(len(levels)-1-j) for j in pos),7**len(pos),bits)
               for table in tables for pos,bits in table]
        leaves=sum(1<<sum(c*7**j for j,c in enumerate(reversed(v))) for v in live)
        packed.append(f'theorem bitmap{i} : bitmap {len(levels)} {rules} = {leaves} := by decide')
        lines.append(f'theorem walk{i} : walk [] {tables} = {len(live)} := by decide')
    packed.append('#print axioms bitmap7')
    Path(f'H7Bits{depth}.lean').write_text('\n'.join(packed)+'\n')
    lines.append('#print axioms walk7')
    Path(f'H7Trie{depth}.lean').write_text('\n'.join(lines)+'\n')

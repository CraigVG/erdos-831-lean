"""Instrument only 32 selected seed orbits of the independent native enumerator."""
from itertools import combinations
from pathlib import Path
import json,random,subprocess,sys

root=Path(sys.argv[1])
seeds=sorted(random.Random(83107).sample(range(100881),32))
source=(root/'independent/verify_seven_enum.cpp').read_text()
def replace_once(old,new):
    global source
    assert source.count(old)==1
    source=source.replace(old,new)
replace_once('st.fill(1);', '''
            const std::set<size_t> chosen{'''+','.join(map(str,seeds))+'''};
            if (!chosen.count(si)) continue;
            long long pre6=lc6,pre7=lc7;
            st.fill(1);''')
replace_once('auto dfs =', 'std::array<unsigned long long,36> nodes{}; auto dfs =')
replace_once('if (lvl == 20)', '++nodes[lvl]; if (lvl == 20)')
replace_once('if (ok) dfs(dfs, 10);','''nodes.fill(0);
            if (ok) dfs(dfs, 10);
            #pragma omp critical
            {
                std::cerr << si << " " << lc6-pre6 << " " << lc7-pre7;
                for (int i=10;i<=35;++i) std::cerr << " " << nodes[i];
                std::cerr << "\\n";
            }''')
Path('seed-profile.cpp').write_text(source)
ranked=set()
for k in range(4,8):
    for l in (root/f'six-seven/evidence/spectrum{k}.jsonl').read_text().splitlines():
        r=json.loads(l)
        for order in r['orders']:
            for labels in combinations('0123456',k):
                ranked.add(''.join(labels[order.index(c)] for c in r['word']))
assert len(ranked)==124968
Path('ranked.txt').write_text('\n'.join(sorted(ranked))+'\n')
subprocess.run(['g++','-O3','-std=c++17','-fopenmp','seed-profile.cpp','-o','seeds'],check=True)
with open('seed-nodes.txt','w') as log:
    subprocess.run(['./seeds','7','ranked.txt','seed-words.txt'],stderr=log,check=True)

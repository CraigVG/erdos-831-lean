"""Summarize H7 pilot receipts and evaluate the explicit enumeration scenario."""
import json,random,statistics as st,sys,math
from pathlib import Path
root=Path(__file__).resolve().parents[1]
r=root/'Pilot/receipts'
def rows(name): return [json.loads(l) for l in (r/(name+'.jsonl')).read_text().splitlines()]
def timing(name): return float((r/(name+'.time')).read_text().split()[0])
def q(xs,p): return sorted(xs)[math.ceil(p*len(xs))-1]
sets={'raw':rows('raw'),'core':[x for x in rows('checked') if x['case'][0]=='M'],
      'full':[x for x in rows('checked') if x['case'][0]=='F'],'sign':rows('sign-checked')}
draw=json.loads((r/'h7-sample.json').read_text())
assert [len(sets[k]) for k in sets]==[200,200,sum(len(ms) for _,ms in draw['full']),40]
for key,data in sets.items():
    times=[v['seconds'] for v in data]
    print(key,len(data),sum(v['accepted'] for v in data),
          'mean median p95 maxRSS_GiB',*[round(v,3) for v in [st.mean(times),st.median(times),q(times,.95),max(v['rss_kib'] for v in data)/2**20]])
assert all(v['accepted'] for k in ('core','raw','full') for v in sets[k])
assert [v['case'] for v in sets['sign'] if not v['accepted']]==['S27']
assert '[propext, Classical.choice, Quot.sound]' in (r/'S27-retry.log').read_text()
six={}
for line in (root/'.lake/hive-h6/checked.jsonl').read_text().splitlines():
    x=json.loads(line);six[x['word'],x['order']]=x
assert len(six)==2330 and all(v['valid'] for v in six.values())
print('six mean/median',st.mean(v['seconds'] for v in six.values()),st.median(v['seconds'] for v in six.values()))
price=1.886208
worker=price/40
mask=sum(v['seconds'] for v in sets['core'])/200*160285/3600
raw=sum(v['seconds'] for v in sets['raw'])/200*160285/3600
full=sum(v['seconds'] for v in sets['full'])/20*842/3600
sign=(sum(v['seconds'] for v in sets['sign'])+timing('S27-retry'))/40*45453/3600
join=timing('H7Join')/24*2578120/3600
canonical6=(timing('H7Prefix')-timing('H7Base'))/84*137998538/3600
canonical7=(timing('H7Prefix')-timing('H7Base'))/84*18053847*7/3600
for k,v in dict(mask=mask,raw=raw,full=full,sign=sign,join=join,canon6=canonical6,canon7=canonical7).items():
    print(k,'worker-hours USD',round(v,2),round(v*worker,2))
bands=(20,24,28,32)
visits=[list(map(int,l.split())) for l in (r/'trie-visits.txt').read_text().splitlines()]
rates={b:timing(f'H7Trie{b}')/sum(row[2] for row in visits if row[0]==b) for b in bands}
print('seconds/expanded node',rates)
seeds=sorted([list(map(int,l.split())) for l in (r/'seed-nodes.txt').read_text().splitlines()])
assert [s[0] for s in seeds]==sorted(random.Random(83107).sample(range(100881),32))
def dfs_hours(s):
    total=0
    for depth in range(10,35):
        n=s[depth-7] if depth!=20 else s[1]
        band=max([b for b in bands if b<=depth] or [20])
        total+=n*rates[band]
    return total/3600
hours=[dfs_hours(s) for s in seeds]
rng=random.Random(83107)
boot=[st.mean(rng.choices(hours,k=32))*100881 for _ in range(10000)]
print('nodes',sum(sum(s[3:-1]) for s in seeds),'seeds 6/7',sum(s[1] for s in seeds),sum(s[2] for s in seeds))
print('DFS low/point/high worker-hours',q(boot,.025),st.mean(hours)*100881,q(boot,.975))
base=mask+full+sign+join+canonical6+canonical7
print('modeled subtotal low/central/high USD',*[(x+base)*worker for x in (q(boot,.025),st.mean(hours)*100881,q(boot,.975))])
print('scenario USD incl overhead low/high', (q(boot,.025)+base)*worker*1.15,(q(boot,.975)+base)*worker*1.5)
from datetime import datetime
instance=json.loads((r/'instance.json').read_text())
delete,=json.loads((r/'deletion.json').read_text())
assert delete['status']=='DONE'
assert all(json.loads((r/name).read_text())==[] for name in ['instances-after.json','disks-after.json'])
life=(datetime.fromisoformat(delete['endTime'])-datetime.fromisoformat(instance['creationTimestamp'])).total_seconds()/3600
print('created-to-deleted minutes, estimated compute USD',round(life*60,2),round(life*price,4))

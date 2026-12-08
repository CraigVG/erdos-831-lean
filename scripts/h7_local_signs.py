"""Sample restricted five-point partition/order pairs and generate the unlisted-mask probes."""
import concurrent.futures,gzip,json,random,sys
from h7_queries import generate
with gzip.open(sys.argv[1],'rt') as stream:
    population=sorted((r['word'],r['order'],r['masks']) for r in map(json.loads,stream) if r['complete'])
assert len(population)==45453
draw=random.Random(83107).sample(population,40)
with concurrent.futures.ProcessPoolExecutor(8) as pool:
    for row in pool.map(generate,[(f'S{i}',w,(o,m)) for i,(w,o,m) in enumerate(draw)]):
        print(json.dumps(row),flush=True)

"""Show no member of the old pool can have the opposite spectrum even after arbitrary deletions."""
from pairs import *
from collections import Counter
from gallery import prior

def main(record):
    t=time.process_time();pool,hashes=prior();hist=Counter();good=0;target=sorted(quota)
    for w in pool:
        spec=sorted(sum(v>>i&1 for v in w)//2 for i in range(7))
        hist[spec[-1]]+=1;good+=all(s>=c for s,c in zip(spec,target))
    o=json.loads(json.dumps(dict(input_sha256=hashes,physical_input_entries=len(pool),maximum_direction=hist,dominates=good)))
    assert good==0;f=D/'pool.json'
    if record:f.write_text(json.dumps(dict(checked=o,cpu_seconds=round(time.process_time()-t,3)),indent=1)+'\n')
    else:assert o==json.loads(f.read_bytes())['checked']
    print(o)
if __name__=='__main__':main('--record' in sys.argv)

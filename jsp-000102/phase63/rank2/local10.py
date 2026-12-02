"""All ten-hole Q5 masks with a nonzero translation period, up to cube isometry."""
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
import argparse,json,time
D=Path(__file__).resolve().parent
def classify():
    out=[]
    for k in range(1,6):
        t=(1<<k)-1;blocks=sorted((x,x^t) for x in range(32) if x<x^t)
        ids={x:j for j,p in enumerate(blocks) for x in p}
        ro=set(combinations(range(16),5));maps=set()
        for p in permutations(range(5)):
            if sum(1<<p[i] for i in range(k))!=t:continue
            xs=[sum(((x>>i)&1)<<p[i] for i in range(5)) for x,_ in blocks]
            for q,_ in blocks:maps.add(tuple(ids[x^q] for x in xs))
        while ro:
            s=min(ro);o={tuple(sorted(f[j] for j in s)) for f in maps}
            assert o<=ro;ro-=o
            m=sum((1<<a)+(1<<b) for j in s for a,b in [blocks[j]])
            out.append((k,m,len(o)*len(list(combinations(range(5),k)))))
    assert sum(w for k,m,w in out)==135408
    return out
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--record",action="store_true");a=ap.parse_args();t=time.process_time()
    rows=classify();s=json.dumps(rows,separators=(",",":"))+"\n";p=D/"local10.json"
    if a.record:p.write_text(s)
    else:assert p.read_text()==s
    print(Counter(k for k,m,w in rows),len(rows),sum(z[2] for z in rows),round(time.process_time()-t,3))

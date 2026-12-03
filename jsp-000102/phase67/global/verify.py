"""Pure integer replay of the physical three-face price and integer second-moment cuts."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from hashlib import sha256
import json,gzip,sys,time
D=Path(__file__).resolve().parent
import gram,exact
def physical_triples():
    q=[]
    for axes in combinations(range(8),3):
        free=sum(1<<i for i in axes)
        for base in range(256):
            if base&free or any(root&~free==base for root in (0,15,113)):continue
            sites={2*i+(base>>i&1) for i in range(8) if not free>>i&1}
            q.append(tuple(j for j,(u,v) in enumerate(exact.E) if u in sites and v in sites))
    assert len(q)==1624 and all(len(row)==10 for row in q)
    return q
def main(record=False):
    start=time.process_time()
    q=physical_triples()
    y=json.loads((D/'cuts.json').read_bytes())['vectors']
    upper=[sum(sorted((sum(weight[k] for k in cube) for cube in q),reverse=True)[:34]) for weight in y]
    sparse=[[(i,b) for i,b in enumerate(v) if b] for v in y]
    a=json.loads((D/'moments.json').read_bytes())['vectors']
    res=[];cost=Counter();orbits=Counter();tot=0;stage=Counter()
    for j,g,w,choices in json.loads(gzip.decompress((D/'exact-pairs.json.gz').read_bytes())):
        alive=[];linear=0
        for c in choices:
            h,d=gram.projection(w,c);tot+=1
            if any(sum(b*h[i] for i,b in t)>u for t,u in zip(sparse,upper)):continue
            linear+=1
            for v in a:
                first=sum(t*z for t,z in zip(v,d))
                second=sum(t*t*z for t,z in zip(v,d))+2*sum(v[i]*v[k]*z for (i,k),z in zip(exact.E,h))
                rem=first%34
                if 34*second-first**2<rem*(34-rem):break
            else:alive.append(c)
        if linear:stage['linear_boards']+=1
        stage['linear_vectors']+=linear
        if alive:res.append([j,g,w,alive]);orbits[g]+=1
        cost[g]+=len(alive)
    raw=json.dumps(res,separators=(',',':')).encode()
    data=dict(input=tot,allowed_three_faces=len(q),prices=len(y),moments=len(a),linear=stage,
              remaining=sum(cost.values()),remaining_boards=len(res),by_marginal=orbits,fillings_by_marginal=cost,digest=sha256(raw).hexdigest())
    dest=D/'verified.json';labels=D/'verified.json.gz'
    if record:
        dest.write_text(json.dumps(dict(checked=data,cpu=round(time.process_time()-start,3)),indent=1)+'\n')
        labels.write_bytes(gzip.compress(raw,mtime=0))
    else:
        assert json.loads(dest.read_bytes())['checked']==json.loads(json.dumps(data))
        assert gzip.decompress(labels.read_bytes())==raw
    print(data,round(time.process_time()-start,3))
if __name__=='__main__':main('--record' in sys.argv)


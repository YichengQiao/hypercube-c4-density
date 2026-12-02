"""Independent endpoints, degree, face, unateness and four-cycle audit, without any optimizer."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import hashlib,json,sys,time
P=Path(__file__).resolve().parent

def check(name):
    raw=(P/(name+'.edges')).read_bytes();rows=[tuple(map(int,l.split())) for l in raw.splitlines()]
    G=set(rows)
    assert len(G)==len(rows) and all(0<=x<y<256 and (x^y).bit_count()==1 for x,y in G)
    adj=[set() for _ in range(256)];cols=[set() for _ in range(8)]
    for x,y in G:
        adj[x].add(y);adj[y].add(x);cols[(x^y).bit_length()-1].add(x)
    double=sum(len(adj[x]&adj[y])==2 for x,y in combinations(range(256),2));assert not double%2
    stats={};hist=None
    for d,limit in ((2,3),(3,9),(4,24),(5,56),(6,132),(7,304)):
        h=Counter()
        for fixed in combinations(range(8),8-d):
            mask=sum(1<<j for j in fixed); bins=Counter(x&mask for x,y in G if not (x^y)&mask)
            for a in range(256):
                if not a&~mask:h[bins[a]]+=1
        stats[d]=[sum(h.values()),min(h),max(h),sum(n for k,n in h.items() if k>limit)]
        if d==2:hist=[h[i] for i in range(5)]
    assert double//2==hist[4]
    unate=[]
    for i,on in enumerate(cols):
        mixed=False
        for j in range(8):
            if i==j:continue
            t={(x in on,(x|1<<j) in on) for x in range(256) if not x&((1<<i)|(1<<j))}
            mixed |= (False,True) in t and (True,False) in t
        unate.append(not mixed)
    return dict(bytes_sha256=hashlib.sha256(raw).hexdigest(),edges=len(G),dirs=list(map(len,cols)),hist=hist,
                D=sum(hist[::2]),Z=hist[0],full=hist[4],caps=stats,unate_axes=[i for i,v in enumerate(unate) if v])

def main(record):
    tick=time.process_time()
    result={n:check(n) for n in ['source-one','source-twentytwo','source-legal','best-z0','best-z9','capped-A','allcaps-A']}
    assert result['source-legal']['edges']==682 and result['source-legal']['full']==0
    for n,v in result.items():
        if n!='source-legal':assert v['edges']==683 and sorted(v['dirs'])==[85]*7+[88]
    x=result['allcaps-A']
    assert x['D']>=53 and x['Z']>=9 and x['full']==18 and all(v[3]==0 for k,v in x['caps'].items() if k>2)
    assert result['best-z9']['Z']>=9 and result['best-z9']['full']==11
    assert result['best-z0']['D']>=53 and result['best-z0']['full']==6
    result=json.loads(json.dumps(result));path=P/'audit.json';cost=round(time.process_time()-tick,3)
    if record:path.write_text(json.dumps(dict(checked=result,cpu=cost),indent=1)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==result
    for name,r in result.items():print(name,r['dirs'],r['hist'],r['unate_axes'])
    print(cost)
if __name__=='__main__':main('--record' in sys.argv)

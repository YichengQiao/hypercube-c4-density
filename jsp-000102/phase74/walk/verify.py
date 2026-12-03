"""Independent edge-list check using unordered pairs and cube faces."""
import collections,itertools,hashlib,sys,json
from pathlib import Path
D=Path(__file__).resolve().parent; J=D.parents[1]
def stats(path):
    edges=set();c=[0]*8
    for s in path.read_text().splitlines():
        x,y=map(int,s.split());assert 0<=x<y<256 and (x^y).bit_count()==1 and(x,y)not in edges
        edges.add((x,y));c[(x^y).bit_length()-1]+=1
    hist=[0]*5
    for a,b in itertools.combinations([2**k for k in range(8)],2):
        for x in range(256):
            if x&(a+b):continue
            q={(x,x+a),(x+b,x+a+b),(x,x+b),(x+a,x+a+b)}
            hist[len(q&edges)]+=1
    assert sum(hist)==1792 and not hist[4] and sum(i*h for i,h in enumerate(hist))==7*len(edges)
    d=sum(abs(t-k)for t,k in zip(sorted(c),[85]*7+[88]))
    return dict(e=len(edges),d=sum(hist[::2]),a_gap=d,counts=c,hist=hist,sha=hashlib.sha256(path.read_bytes()).hexdigest())
if __name__=='__main__':
    expected=json.loads((D/'result.json').read_bytes())['checked']['outputs']
    for name,v in expected.items():assert stats(D/name)==v
    print(expected)

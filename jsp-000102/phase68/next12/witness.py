"""Print and verify the equality construction without using a seven-cube checker."""
import json, hashlib, itertools, sys
from pathlib import Path
P=Path(__file__).resolve().parent
def main():
    if '--export' in sys.argv:
        search=json.loads((P.parent/'construction/search.json').read_bytes())['checked']['cases']
        h,v,H,_,sigma,_=next(t['source'] for t in search if t['source'][1]==56)
        g=[]
        for x in range(64):
            if H>>x&1 ==0:g.append((x,64+x))
            for i in range(6):
                y=x^(1<<i)
                if y<x:continue
                parity=(x% (1<<i)).bit_count()+(sigma>>x&1)+(sigma>>y&1)
                low=(parity%2==0)
                if low:g.append((x,y))
                if low^((H>>x&1)==(H>>y&1)):g.append((x+64,y+64))
        b=''.join(f'{x} {y}\n' for x,y in sorted(g)).encode()
        f=P/'h12-300.edges'
        if f.exists():assert f.read_bytes()==b
        else:f.write_bytes(b)
    path=P/'h12-300.edges';b=path.read_bytes();ls=[tuple(map(int,r.split())) for r in b.splitlines()];g=set(ls)
    assert len(g)==len(ls)==300 and all(0<=x<y<128 and (y^x).bit_count()==1 for x,y in g)
    directions=[sum(y-x==1<<i for x,y in g) for i in range(7)]
    hist=[0]*5
    for i,j in itertools.combinations(range(7),2):
        for x in range(128):
            u=x^(1<<i);v=x^(1<<j)
            if x>=min(u,v):continue
            w=v^(1<<i);hist[sum(e in g for e in ((x,u),(x,v),(u,w),(v,w)))]+=1
    assert sum(hist)==672 and hist[4]==0 and directions[-1]==52 and sum(directions[:6])==248
    r=dict(count=len(g),directions=directions,squares=hist,sha256=hashlib.sha256(b).hexdigest())
    path=P/'h12-300.json'
    if '--export' in sys.argv and not path.exists():path.write_text(json.dumps(r,indent=1)+'\n')
    assert r==json.loads(path.read_bytes());print(r)
if __name__=='__main__':main()


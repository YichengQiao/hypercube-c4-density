"""An explicit square-free labelling of exact distance 21 at 59 defects."""
import json,sys,gzip
from collections import Counter
from pathlib import Path
D=Path(__file__).resolve().parent
def endpoints(e):
    x,i=divmod(e,8)
    return x,x^(1<<i)
def check():
    ix=41622
    v,w=json.load(gzip.open(D/'geometry.gz'))['words'][ix]
    w=set(w)
    assert len(w)==21
    d=sorted(Counter(x for e in w for x in endpoints(e)).values(),reverse=True)
    for s in range(129):
        assert min(len(w),sum(d[:s]))<=4*s-sum(x.bit_count()for x in range(s))
    def before(x,y):return (x&((x^y)-1)).bit_count()%2
    a=[[] for _ in range(256)]
    for e in w:
        x,y=endpoints(e)
        a[x].append(y);a[y].append(x)
    b={}
    for x in range(256):
        if x in b:continue
        b[x]=0
        todo=[x]
        while todo:
            u=todo.pop()
            for y in a[u]:
                z=b[u]^before(u,y)^1
                if y in b:assert b[y]==z
                else:b[y]=z;todo.append(y)
    def selected(x,i):
        y=x^(1<<i)
        return before(x,y)^b[x]^b[y]
    h=set(8*x+i for x in range(256)for i in range(8)if not x>>i&1 and selected(x,i))
    assert w<=h
    g=h-w;c=Counter()
    for x in range(256):
        for i in range(8):
            if x>>i&1:continue
            for j in range(i):
                if x>>j&1:continue
                q={8*x+i,8*x+j,8*(x+2**i)+j,8*(x+2**j)+i}
                assert len(q&h)%2
                c[len(q&g)]+=1
    assert c[4]==0 and c[2]+c[0]==59
    return dict(index=ix,edits=sorted(w),spins=sorted(x for x in b if b[x]),
                degrees=d[:8],size=len(g),occupancy=[c[j]for j in range(5)])
if __name__=='__main__':
    assert __debug__
    x=check();print(x)
    f=D/'sharp.json'
    if '--record'in sys.argv:f.write_text(json.dumps(x,indent=2)+'\n')
    else:assert json.load(open(f))==x

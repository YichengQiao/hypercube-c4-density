"""Assign geometry and loss-window captions to the original grouped CNF."""
from multiple import *
def lines(rows):
    return ''.join(' '.join(map(str,v))+'\n'for v in rows).encode()
def labels(h,ds,n,cs,core_ids):
    tags=[];rules=[];active=[]
    for x in range(64):
        for i in range(6):
            if x>>i&1:continue
            k=32*i + x%2**i + x//2**(i+1)*2**i
            tags.extend([[0,k],[1,k]])
            if not ((h>>x)|(h>>(x+2**i)))&1:active.append(k)
    for k in active:tags.append([2,k]);rules.extend([[0,k],[1,k]])
    for pair in range(15):
        for sheet in range(2):
            rules.extend([2+sheet,pair*16+y]for y in range(16))
    tags.extend([3,i]for i in range(len(ds)));rules.append([7])
    for d in range(6):
        cap=64-sum(k//32==d for k in active)
        limits=[cap-v[d] for v in ds];width=1+max(limits)
        def build(l,r):
            if r-l==1:return 1
            mid=(l+r)//2;x=build(l,mid);y=build(mid,r)
            out=min(r-l,width)
            tags.extend([4,d,l,r,k] for k in range(1,out+1))
            rules.extend([4,d,l,mid,r,i,j]for i in range(x+1)for j in range(y+1)if 1<=i+j<=out)
            return out
        build(0,cap)
        rules.append([5,d,width]);rules.extend([6,i,d,1+lim]for i,lim in enumerate(limits))
    assert len(tags)==n and len(rules)==len(cs)
    return {'goals.txt':lines(ds),'tags.txt':lines(tags),'lines.txt':lines(rules[int(ix)-1]for ix in core_ids.split())}


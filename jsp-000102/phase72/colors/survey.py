from pathlib import Path
import gzip,json,sys
from itertools import combinations
from collections import Counter
D=Path(__file__).resolve().parent
C=D.parent/'p246'
def read(n):
    return json.loads(gzip.decompress((C/f'{n}.json.gz').read_bytes()))['checked']
ids=[(x,i)for x in range(64)for i in range(6)if not x>>i&1]
idx={key:i for i,key in enumerate(ids)}
squares=[tuple(idx[v]for v in [(x,i),(x,j),(x+2**i,j),(x+2**j,i)])for x in range(64)for i,j in combinations(range(6),2)if not x&(2**i+2**j)]
def samples():
    group=read('groups')
    for key in ['tri','tri4']:
        for chart in read(key):
            if chart['complete']:
                for i,w in enumerate(chart['words']):
                    yield chart['id'],i,group[chart['id']][0],int(w,16)
def cat(w):
    return [(w>>(2*i)&3).bit_count()for i in range(192)]
def spec(t):
    return tuple(sum(v for (_,j),v in zip(ids,t)if j==i)for i in range(6))
def partition(w):
    t=cat(w)
    eq=[tuple(i for i in q if t[i]==1)for q in squares if all(t[i]for i in q)]
    parent=list(range(192))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    while True:
        join=False
        for q in eq:
            c=[(root(i),(w>>(2*i)&1))for i in q]
            rs={r for r,_ in c}
            if len(rs)!=2 or len(set(c))>2:continue
            x,y=sorted(rs)
            parent[y]=x;join=True
        if not join:break
    groups={}
    for i in range(192):
        if t[i]==1:groups.setdefault(root(i),[]).append(i)
    return t,eq,sorted(groups.values(),key=lambda v:-len(v))
if __name__=='__main__':
    hist=Counter()
    for k,(_,_,_,w) in enumerate(samples()):
        if k%13:continue
        t,eq,c=partition(w)
        n=t.count(1);d=n-len(c[0])
        hist[(n,d,len(c))]+=1
    print(sum(hist.values()),hist.most_common(10))
    print(Counter(j//10 for _,j,_ in hist.elements()))
    print(Counter(j//10 for _,_,j in hist.elements()))

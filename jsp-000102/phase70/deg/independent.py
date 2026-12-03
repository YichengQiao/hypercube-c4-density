"""Fixed 246+246 case via physical five-faces and degree histograms."""
from make import D,words
from collections import Counter,defaultdict
import itertools,time,sys
sys.path.insert(0,str(D.parents[1]/'phase69/three246'))
from far import marked,possible,convert

def cut(g,d):
    f=[set(),set()];u=set()
    for j,w in enumerate(g[:6]):
        if j==d:
            u={x for x in range(32)if w>>x&1};continue
        def drop(x):return x%(1<<d)+(x>>(d+1)<<d)
        for b,x in enumerate(x for x in range(64)if not x>>j&1):
            if w>>b&1:f[x>>d&1].add((drop(x),drop(x+2**j)))
    return frozenset(f[0]),frozenset(f[1]),frozenset(u)

def sig(f):
    d=Counter(v for e in f for v in e)
    return tuple(sorted(tuple(sorted((min(d[x],d[y]),max(d[x],d[y])) for x,y in f if y-x==1<<i))for i in range(5)))
def low():
    best=defaultdict(int)
    for a,b,u in marked():
        k=sig(a)
        best[k]=max(best[k],len(b))
    count=Counter(); candidates=[]
    for g in words(131):
        for j,w in enumerate(g[:6]):
            if w.bit_count()!=25:continue
            a,b,u=cut(g,j)
            c=best[sig(a)]+best[sig(b)]
            count[c]+=1
            if c>=111:candidates.append((a,b))
    assert count=={56:236,55:216,0:30} and not candidates
    return count

from functools import cache
@cache
def spec(f):
    return tuple(sum(y-x==1<<i for x,y in f)for i in range(5))
@cache
def perms(k):
    a=[sum((x>>r&1)<<k[r]for r in range(5))for x in range(32)]
    return [tuple(y^v for y in a)for v in range(32)]
def slots(f):
    return tuple(sum(1<<(x%(1<<i)+(x>>(i+1)<<i))for x,y in f if y-x==1<<i)for i in range(5))
def word(s):return sum(1<<i for i in s)
def independent():
    forbidden=low()
    seeds=[]
    for g in words(132):
        for j,w in enumerate(g[:6]):
            if w.bit_count()!=25:continue
            a,b,V=cut(g,j)
            for _,d,U in possible(a):
                for _,e,W in possible(b):
                    if len(d)+len(e)>=110:
                        seeds.append((a,b,d,e,V,U,W))
    assert Counter(len(s[2])+len(s[3])for s in seeds)=={110:24,111:4}
    hist=[0]*4
    out=[]
    for x,y,d,e,v,u,w in seeds:
      for seed in seeds:
        for flip in (0,1):
            a,b,c,f,r,t,l=seed
            if flip:a,b,c,f,t,l=b,a,f,c,l,t
            if len(c)!=len(d) or len(f)!=len(e):continue
            interesting=[(i,j)for i in range(5)for j in range(5)
                         if spec(c)[i]==spec(d)[j]and spec(f)[i]==spec(e)[j]]
            for p in itertools.permutations(range(5)):
                if not all(y in interesting for y in enumerate(p)):continue
                for chart in perms(p):
                    if not all(convert(chart,i,j) in d for i,j in c):continue
                    if not all(convert(chart,i,j) in e for i,j in f):continue
                    hist[0]+=1
                    m=frozenset(convert(chart,i,j)for i,j in a)
                    n=frozenset(convert(chart,i,j)for i,j in b)
                    fs=(x,y,m,n,d,e)
                    counts=tuple(85-sum(spec(g)[i]for g in fs)for i in range(5))
                    if sum(counts)>101 or max(counts)>21:continue
                    hist[1]+=1
                    if sum(counts)-min(counts)>82:continue
                    hist[2]+=1
                    R,T,L=[frozenset(chart[i] for i in q)for q in (r,t,l)]
                    B=set(range(32))-(R&T&L)-(v&u&w)
                    assert len(B)<=11
                    if len(B)==11:
                        hist[3]+=1
                        assert any(i in B and j in B for i,j in d&e)
                    out.append((*counts,*(i for f0 in fs for i in slots(f0)),*map(word,(v,u,w,R,T,L))))
    assert hist==[80,67,41,1] and len(out)==len(set(out))
    return sorted(out),dict(forbidden=forbidden,stages=hist)

def text(rows):
    return ''.join(' '.join(map(str,r))+'\n'for r in rows)
if __name__=='__main__':
    start=time.process_time()
    rows,data=independent()
    assert text(rows).encode()==(D/'patterns.txt').read_bytes()
    print(data,round(time.process_time()-start,3))

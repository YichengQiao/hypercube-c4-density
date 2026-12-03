from align import *
import time
def halves(p):
    a,b,v=p
    for s in (0,1):
        offset=16*s
        r=set()
        for i,F in enumerate((a,b)):
            r.update((x-offset+16*i,y-offset+16*i)for x,y in F if x//16==y//16==s)
        r.update((x-offset,x-offset+16) for x in v if x//16==s)
        yield frozenset(r)
def spec(F):
    return [sum(y-x==1<<i for x,y in F)for i in range(5)]
@lru_cache(None)
def marked():
    return [(decode(a,(d+1)%6,d,s))for a in range(122)for d in range(6) for s in (0,1)]
@lru_cache(None)
def possible(ref):
    seen=set()
    counts=spec(ref)
    for low,other,v in marked():
        if len(low)!=len(ref):continue
        k=spec(low)
        if sorted(k)!=sorted(counts):continue
        for f in itertools.permutations(range(5)):
            if [k[i] for i in f]!=counts:continue
            perm=[sum((x>>a&1)<<r for r,a in enumerate(f)) for x in range(32)]
            for j in range(32):
                p=[x^j for x in perm]
                if not all(convert(p,x,y)in ref for x,y in low):continue
                G=frozenset(convert(p,x,y)for x,y in other)
                U=frozenset(p[x] for x in v)
                z=sum(x<16 for x in U)
                key=(sum(y<16 for x,y in G),sum(x>=16 for x,y in G),sum(y-x==16 for x,y in G),z,len(U)-z)
                seen.add((key,G,U))
    return seen
def heavy(t):
    roots=list(halves(decode(*t)))
    for r in roots:
        c=possible(r)
        print(t,len(r),spec(r),len(c),Counter(i for i,_,_ in c))
    prs=[(a,b) for a in possible(roots[0]) for b in possible(roots[1])if tuple(x+y for x,y in zip(a[0],b[0]))==(46,44,22,22,23)]
    print('pairs',len(prs))
if __name__=='__main__':
    t=time.process_time()
    for a in build()[(5,2,44,40,23)]:heavy(a)
    print(time.process_time()-t)

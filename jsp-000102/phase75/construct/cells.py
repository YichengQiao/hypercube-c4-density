"""Direct physical Q3 classification of the signed diagonal sum."""
from collections import Counter
import itertools,json
edges=[(x,x^(1<<d))for d in range(3)for x in range(8)if not (x>>d&1)]
def local(raw):
    f={v if v[0]<v[1]else (v[1],v[0]) for v in raw}
    e=lambda x,y:(min(x,y),max(x,y))in f
    total=empty=opp=adj=one=three=0
    for a,b,c in [(1,2,4),(2,4,1),(4,1,2)]:
        for x in (0,c):
            sq=[x,x^a,x^a^b,x^b]
            w=[e(sq[i],sq[i-1]) for i in range(4)]
            n=sum(w)
            if n==4:return
            if n==1:one+=1;continue
            if n==3:three+=1;continue
            if n==0:empty+=1
            elif w[0]==w[2]:opp+=1
            else:adj+=1
            for i in range(2):
                if e(sq[i],sq[i]^c)!=e(sq[i+2],sq[i+2]^c):
                    total+=1 if w[i+1]==w[i+2]else -1
    return (total,empty,opp,adj,one,three)
def census():
    out=Counter()
    for z in range(4096):
        s=local([x for i,x in enumerate(edges)if z>>i&1])
        if s:out[s]+=1
    assert sum(out.values())==2902
    return out
if __name__=='__main__':
 for (t,z,o,h,a,b),n in sorted(census().items()):
     if 3*t+4*z+2*o<0:print((t,z,o,h,a,b),n)


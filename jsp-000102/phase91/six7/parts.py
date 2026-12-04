"""Greedy covering by intersections, trying every seed within each source."""
from groups import *
def split(base,F,cost):
 F=sorted(F)
 while F:
    top=None
    for x in F:
       g=x;v=[x]
       while True:
          pos=min(((301-(g&y).bit_count(),y)for y in F if y not in v),default=(1000,0))
          if pos[0]>cost:break
          v.append(pos[1]);g&=v[-1]
       key=(-len(v),301-g.bit_count(),g)
       if top is None or key<top[0]:top=key,v
    v=top[1];F=[y for y in F if y not in v]
    assert 301-core(v).bit_count()<=cost
    yield v
def parts(k=7,cost=4):
 G=generate(k)
 return [(i,q,j,W) for i,(q,F)in enumerate(G.items()) for j,W in enumerate(split(q,F,cost))]
if __name__=='__main__':
 G=generate(7)
 for c in (3,4,5,6):
    A=[v for q,F in G.items() for v in split(q,F,c)]
    print(c,len(A),collections.Counter(len(v)for v in A))

"""Five sites on a square with a pendant along a common axis."""
from itertools import product,combinations
from ztest import *
def generate():
    axes=(5,6,7)
    sites=set(range(5))
    for C in product(axes,repeat=5):
      if C.count(5)!=1 or C.count(6)!=2 or C.index(6)>C.index(7):continue
      for u,v in product([x for x in sites if C[x]==6],[x for x in sites if C[x]==7]):
        K={slot(s,j)for s in sites for j in axes if C[s]!=j}
        K.remove(slot(u,7));K.remove(slot(v,6));assert len(K)==8
        for s in sites:
            for j in (0,1,2):
                v=s^(1<<j)
                if v in sites and C[s]!=C[v]:K.add(slot(s,j))
        options=[]
        for j in axes:
            color=[s for s in sites if C[s]==j]
            cut={slot(s,k)for s in color for k in range(8)if (s^(1<<k))not in color}
            n=len(cut)//2-len(cut&K)
            if n<0:break
            L=sorted(e for e in cut-K if e%8 not in axes and 
                     not(e//8 in sites and (e//8^(1<<(e%8)))in sites))
            options.append(combinations(L,n))
        else:
            for extra in product(*options):
                W=K.union(*extra);assert len(W)==15
                if len(facets(W))>=53:yield sorted(W)
def survivors():
    cuts=[set()]
    for s in range(5):
        a={slot(s,k)for k in range(8)}
        cuts+=[c^a for c in cuts]
    for w in generate():
        if sum(sum(t%8==k for t in w)%2 for k in range(8))not in (1,7):continue
        if min(len(c^set(w))for c in cuts)<15:continue
        yield w
if __name__=='__main__':
    data=list(survivors());print(len(data))

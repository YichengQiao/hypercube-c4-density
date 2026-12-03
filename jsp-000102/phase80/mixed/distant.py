"""Five sites on a square with a pendant along a distinguished axis."""
from itertools import product,combinations
from five import slot,faces
from collections import Counter
def generate():
    axes=(2,6,7)
    sites=set(range(5))
    for C in product(axes,repeat=5):
        if {C[0],C[4]}!={6,7}:continue
        K={slot(s,j)for s in sites for j in axes if C[s]!=j}
        assert len(K)==9
        for s in sites:
            for j in (0,1):
                v=s^(1<<j)
                if v in sites and C[s]!=C[v]:K.add(slot(s,j))
        options=[]
        for j in axes:
            color=[s for s in sites if C[s]==j]
            cut={slot(s,k)for s in color for k in range(8)if (s^(1<<k))not in color}
            n=len(cut)//2-len(cut&K)-int(j==7)
            if n<0:break
            L=sorted(e for e in cut-K if e%8 not in axes and 
                     not(e//8 in sites and (e//8^(1<<(e%8)))in sites))
            options.append(combinations(L,n))
        else:
            for extra in product(*options):
                W=K.union(*extra);assert len(W)==14

                D=sum(u%2 for u in Counter(f for e in W for f in faces(e)).values())
                if D>=46:yield sorted(W)
def survivors():
    cuts=[set()]
    for s in range(5):
        a={slot(s,k)for k in range(8)}
        cuts+=[c^a for c in cuts]
    for w in generate():

        if min(len(c^set(w))for c in cuts)<14:continue
        yield w
if __name__=='__main__':
    data=list(survivors());print(len(data))

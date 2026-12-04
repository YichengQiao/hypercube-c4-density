"""Select common lower words of the direct 302 parents and attach all aligned 301 labels missing at most one edge."""
from scan import *
from itertools import combinations
def clusters(k):
    X=selected(k)
    B=[int(i,16)for i,g in json.load(gzip.open(P/f'grow{k}.gz'))]
    S=set(B)
    for b in B:
        W={z&b for z in S if (z&b).bit_count()>=292}
        S.update(W)
    # A first pilot uses only targets with identical six ordinary columns.
    # All retained incidences are explicitly checked.
    H=(1<<384)-1
    by=collections.defaultdict(list)
    for i,d,f in X:by[f&H].append((i,d,f))
    R=[]
    for z in sorted(S):
        X=[i for i,d,f in by[z&H]if (z&~f).bit_count()<=1]
        if X:R.append([hex(z),z.bit_count(),X])
    R.sort(key=lambda r:-len(r[-1])*1.15**(r[1]-302))
    return R
if __name__=='__main__':
    for k in(2,7):
        r=clusters(k)
        print(k,len(r),[(i,e,len(x))for i,(q,e,x)in enumerate(r[:20])])

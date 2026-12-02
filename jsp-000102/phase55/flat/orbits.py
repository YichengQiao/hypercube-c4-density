"""Quotient labelled Q7 words by named, verified axis permutations and translations."""
from collections import defaultdict,Counter
from itertools import permutations
from functools import lru_cache
from flat import old

@lru_cache(None)
def profile(w):
    hit=[[old.on(w,old.eid(7,x,i)) for i in range(7)] for x in range(128)]
    deg=[sum(h) for h in hit]
    tags=tuple(tuple(sorted(Counter((min(deg[x],deg[x^1<<i]),max(deg[x],deg[x^1<<i])) for x in range(128) if not old.on(x,i) and hit[x][i]).items())) for i in range(7))
    colors=tuple((deg[x],tuple(sorted((hit[x][i],deg[x^1<<i]) for i in range(7)))) for x in range(128))
    return tags,colors

@lru_cache(None)
def moves(p):
    return tuple(sum(old.on(x,i)<<j for i,j in enumerate(p)) for x in range(128))

def match(w,v):
    if w==v:return True
    raw,A=profile(w);aim,B=profile(v); palette=sorted(set(raw))
    if set(aim)!=set(raw):return False
    name=tuple(palette.index(y) for y in raw);tar=tuple(palette.index(y) for y in aim)
    freq=Counter(A);x=min(range(128),key=lambda z:freq[A[z]])
    Y=[y for y in range(128) if B[y]==A[x]]
    for p in permutations(range(7)):
        if any(name[i]!=tar[j] for i,j in enumerate(p)):continue
        f=moves(p)
        for y in Y:
            t=f[x]^y
            if all(A[z]==B[f[z]^t] for z in range(128)):
                if all(old.on(v,old.eid(7,f[q]^t,p[i])) for e in old.support(w) for q,i in [old.edges(7)[e]]):
                    assert w.bit_count()==v.bit_count()
                    return True
    return False

def representatives(words):
    groups=defaultdict(list)
    for w in sorted(words):
        ax,colors=profile(w)
        key=(tuple(sorted(ax)),tuple(sorted(Counter(colors).items())))
        if not any(match(w,v) for v in groups[key]):groups[key].append(w)
    return sorted(v for g in groups.values() for v in g)

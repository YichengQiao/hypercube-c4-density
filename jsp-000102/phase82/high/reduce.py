"""The complete small-side bank under the degree-three requirement."""
from geometry import *
def dup(t):
    if not(t/'seed').exists():cc(J/'phase81/axis/upper.cpp',t/'seed')
    raw=run([t/'seed',8,12]).stdout
    from collections import Counter
    result=[]
    for l in raw.splitlines():
        w=list(map(int,l.split()))
        d=Counter(y for e in w for y in (e//8,(e//8)^(1<<(e%8))))
        if max(d.values())<=3:result.append(w+[e+1024 for e in w])
    return result

from profiles import *
def domain():
    types,qs=stats()
    out=set()
    for a,b in combinations_with_replacement(types,2):
        for v in set(permutations(b)):
            s=tuple(sorted(85-x-y for x,y in zip(a,v)))
            if s in qs:out.add(min(tuple(sorted(zip(a,v))),tuple(sorted(zip(v,a)))))
    return sorted(out)
def lo(x,d):return (x%(1<<d))+((x>>d)<<(d+1))

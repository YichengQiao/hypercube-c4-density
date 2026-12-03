"""Use only explicitly verified isometries for the terminal model."""
from itertools import product,permutations
def columns(r):
    return tuple(85-sum(v.bit_count()for v in r[d::5])for d in range(2,7))
def objectof(r):
    return tuple(r[:2]),columns(r),tuple(tuple(r[i:i+5])for i in (12,17,22,27))
def move(mask,pos):
    result=0
    while mask:
        t=mask& -mask;result|=1<<pos[t.bit_length()-1];mask^=t
    return result
def maps(a,b,c,d):
    # Source room order c, sheet order d. Send Q5 sites via p then XOR t.
    ha,va,ea=a;hb,vb,eb=b
    if (ha[0]&ha[1]).bit_count()!=(hb[0]&hb[1]).bit_count():return
    r=[j^(2*c+d)for j in range(4)]
    for p in permutations(range(5)):
        if not all(va[j]==vb[t] and all(ea[k][j].bit_count()==eb[r[k]][t].bit_count()for k in range(4)) for j,t in enumerate(p)):continue
        pos=[sum(((x>>j)&1)<<t for j,t in enumerate(p))for x in range(32)]
        for l in range(32):
            sites=[x^l for x in pos]
            if any(move(ha[i],sites)!=hb[i^c] for i in range(2)):continue
            for j,t in enumerate(p):
                es=[(z%(1<<t))+((z>>(t+1))<<t)for x,z in enumerate(sites)if not x>>j&1]
                if any(move(ea[k][j],es)!=eb[r[k]][t]for k in range(4)):break
            else:return [list(p),l,c,d]
def partition(rows):
    objs=list(map(objectof,rows));reps=[];allmaps=[]
    for i,a in enumerate(objs):
        for j,c,d in product(reps,range(2),range(2)):
            f=maps(a,objs[j],c,d)
            if f:break
        else:
            reps.append(i);j=i;f=[list(range(5)),0,0,0]
        allmaps.append([j,*f])
    return reps,allmaps

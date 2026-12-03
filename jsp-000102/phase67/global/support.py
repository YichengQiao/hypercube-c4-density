"""Finite histogram prices for high physical Q5 and Q6 cells."""
from functools import cache
from itertools import combinations,product
from math import comb
from collections import defaultdict
import json
import catalogue
@cache
def h6():
    return {e:{s for s,dist in h} for e,h in catalogue.high().items()}
@cache
def h5():
    out=defaultdict(set)
    for e,w,n in json.loads((catalogue.J/'phase19/catalogue/five.json').read_bytes())['checked']['classes']:
        d=[0]*32
        for k in range(5):
            for x in range(32):
                if x>>k&1:continue
                ix=16*k+(x&((1<<k)-1))+((x>>(k+1))<<k)
                if w>>ix&1:d[x]+=1;d[x^(1<<k)]+=1
        for b in (0,1):
            ds=[v for x,v in enumerate(d) if x.bit_count()%2==b]
            if min(ds)>=2:out[e].add(tuple(ds.count(j) for j in range(2,6)))
    return out

@cache
def records6(k,r):
    out=[]
    for c in range(k,min(4,k+k%2+2*r)+1):
      S=158-3*((k+1)//2)-3*r+c
      for a5 in range(33):
        # S=32+3a4+9a5+19c
        a4,rem=divmod(S-32-9*a5-19*c,3)
        a3=32-c-a5-a4
        if rem or min(a3,a4)<0:continue
        e=3*a3+4*a4+5*a5+6*c
        if e>132 or (e>=131 and (a3,a4,a5,c) not in h6()[e]):continue
        out.append((a3,a4,a5,c))
    return out

@cache
def records5(k):
    out=[]
    for c in range(k,3):
      for a4 in range(17-c):
       for a3 in range(17-c-a4):
        a2=16-c-a4-a3
        e=2*a2+3*a3+4*a4+5*c
        if e>56 or (e>=55 and (a2,a3,a4,c) not in h5()[e]):continue
        # At most 40 actual three-faces have a star on the marked side.
        if a3+4*a4+10*c>40:continue
        out.append((a2,a3,a4,c))
    return out

@cache
def cap6(k,r,weight):
    vals=records6(k,r)
    if not vals:raise ValueError((k,r))
    return max(sum(q*b for q,b in zip(row,weight)) for row in vals)

@cache
def cap5(k,weight):
    return max(sum(q*b for q,b in zip(row,weight)) for row in records5(k))

def forms(dim):
    # Four adjacent local degree populations sum to the face's shore size.
    # Primitive planes of the integer hull for the Q5 set or fixed-r Q6 set.
    import numpy as np
    from scipy.spatial import ConvexHull,QhullError
    from math import gcd
    pools=[records5(k) for k in range(3)] if dim==5 else [records6(k,r) for k in range(4) for r in range(5)]
    funcs=set()
    for rows in pools:
        pts=np.array([r[1:] for r in rows])
        if len(pts)<4:continue
        if np.linalg.matrix_rank(pts-pts[0])<3:
            continue
        hull=ConvexHull(pts)
        for ids,plane in zip(hull.simplices,hull.equations):
            a,b,c=pts[ids]
            v=np.cross(b-a,c-a)
            if sum(v*plane[:3])<0:v=-v
            g=gcd(*map(int,v))
            funcs.add((0,*map(int,v//g)))
    return sorted(funcs)

if __name__=='__main__':
    print('Q5 planes',forms(5))
    print('Q6 #',len(forms(6)))


"""Necessary horizontal repair and transport parameters for 55 parity defects."""
from collections import Counter,defaultdict
from itertools import product
import argparse,json,time
from pathlib import Path
HERE=Path(__file__).resolve().parent;JSP=HERE.parents[1]
def feasible(v,k,l,s,R,t):
    # A, B are minimum on their own horizontal facets. Both have at most
    # floor(R/2) cut hits, and both copied repairs have length at least t.
    cap=min(3*s,R//2,(k+l+R-t)//2)
    for ar,br in product(range(min(k,cap)+1),range(min(l,cap)+1)):
        for overlap in range(max(0,ar+br-R),min(ar,br)+1):
            # On R the projected edge indicator equals 1 xor A xor B.
            p_on=R-ar-br+2*overlap
            ao,bo=k-ar,l-br
            # Off R the projected edge indicator equals A xor B.
            outside_twice=ao+bo+p_on-v
            if 0<=outside_twice<=2*min(ao,bo) and not outside_twice%2:
                return True
    return False
def groups(t):
    import bounds
    upper={str(u):bounds.cost(7,u) for u in range(0,55,2)}
    assert bounds.cost(8,55)==21
    # The main driver runs the two indicated empty seed censuses.
    assert (upper["28"], upper["30"])==(11,12)
    upper["28"],upper["30"]=10,11

    ans=[]
    for v in (1,3,5,7,9,11,13):
        for a in range(0,(55-v)//2+1,2):
            b=55-v-a
            if b-a>6*v:continue
            u,w=upper.get(str(a),448),upper.get(str(b),448)
            if u is None or w is None:continue
            for k in range((a+5)//6,u+1):
                if 6*k-a>k*(k-1):continue
                for l in range((b+5)//6,min(w,k+v)+1):
                    if abs(l-k)>v or 2*min(k,l)+v<t or 6*l-b>l*(l-1):continue
                    if a==b and k>l:continue
                    for s in range(65):
                        if k+l+s<t or not (k+l+s)%2:continue
                        lb=7*s-2*sum(i.bit_count() for i in range(s))
                        U=min(7*s,k+l+v)
                        R=[r for r in range(lb,U+1,2) if feasible(v,k,l,s,r,t)]
                        if R:ans.append([v,a,b,k,l,s,R])
    return ans
if __name__=='__main__':
    for t in (21,19,17):
        ts=groups(t);print(t,len(ts),Counter(row[0] for row in ts))
        print(sorted({(r[1],r[3]) for r in ts}|{(r[2],r[4])for r in ts}))
        if t==21:print(ts)

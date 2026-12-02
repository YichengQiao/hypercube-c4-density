"""Exact max-plus projections, using direction totals on the disjoint affine faces."""
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import json
from math import comb
H=Path(__file__).resolve().parent
def itermax(row,k):
    out={0:0}
    for _ in range(k):
        nxt={}
        for a,b in out.items():
            for d,z in row.items():
                s=a+d
                if s not in nxt or nxt[s]<b+z:nxt[s]=b+z
        out=nxt
    return out
def price():
    four=dict(json.loads((H.parent.parent/'phase61/upper/pricing.json').read_bytes())['checked']['byedge'])
    five={}
    for n in range(54):
        opposite={}
        for a,x in four.items():
            for b,y in four.items():
                k=n-a-b
                if 0<=k<=16:opposite[k]=max(opposite.get(k,-10**19),x+y)
        five[n]=itermax(opposite,5).get(n,-10**19)
    five.update({e:m for e,_n,m,*_w in json.loads((H/'five.json').read_bytes())['checked']['anchored']})
    q4=itermax(four,16)
    q5=itermax(five,8)
    # For A there are C(7,k) coordinate choices avoiding the heavy direction and C(7,k-1) containing it.
    bound4=35*q4[340]+35*q4[343]
    b5=F(21*q5[425]+35*q5[428],4)
    return dict(Q4_340=q4[340],Q4_343=q4[343],Q5_425=q5[425],Q5_428=q5[428],aggregates=[str(1120*max(four.values())),str(bound4),str(b5)],five=five)
if __name__=='__main__':print(price())

"""Signed six-face losses and degree-six omissions, enumerated for a fixed A448 chart."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import json, sys, time

ROOT=(0,15,240)
D=range(8)
P=tuple(combinations(D,2))
SEG=[[sum(((x>>i)&1)==s and ((x>>j)&1)==t for x in ROOT) for s,t in product(range(2),repeat=2)] for i,j in P]


def normal(extra):
    if extra==0:
        for leaves in combinations(range(1,8),5):
            other=tuple(set(range(1,8))-set(leaves))
            yield tuple(sorted([(0,j) for j in leaves]+[tuple(sorted(other))]))
    else:
        yield tuple(sorted(tuple(sorted((extra,j))) for j in range(1,8) if j!=extra))


def half(i,b,L,m,regular):
    # Six-face loss sum with side bit b. k is 2 on zero and 1 on one.
    k=2-b
    odd=sum(sum(row[v]%2 for v in range(4) if (v>>(1 if i==p[0] else 0))%2==b)
            for p,row in zip(P,SEG) if i in p)
    num=4888-37*k-odd-2*L-10*m
    f,r=divmod(num,16)
    return not r and 0<=m<=34 and (297<=f<=301 if regular and i else 0<=f)


@cache
def options(i,l,regular):
    tot=(8*(85 if i else 88)-639-l)//5
    return [(s,m,tot-m) for s in range(l+1) for m in range(tot+1)
            if half(i,0,l-s,tot-m,regular) and half(i,1,s,m,regular)]


def configurations(regular, reduced=False):
    for extra in (0,1,4):
        seen=set()
        for losses in normal(extra):
            group=tuple(sum(i<4 for i in p) for p in losses if 0 not in p)
            if reduced and group in seen:continue
            seen.add(group)
            ls=[sum(i in p for p in losses) for i in D]
            signed=[options(i,l,regular) for i,l in enumerate(ls)]
            # Specify for each incidence which signed six-face carries its loss.
            columns=[]
            for i in D:
                ids=[j for j,p in enumerate(losses) if i in p]
                columns.append([(set(sel),m,mm) for s,m,mm in signed[i] for sel in combinations(ids,s)])
            for rows in product(*columns):
                credits=[[v%2 for v in row] for row in SEG]
                for n,(i,j) in enumerate(losses):
                    s=2*int(n in rows[i][0])+int(n in rows[j][0])
                    credits[P.index((i,j))][s]+=2
                terms=[(2*i+s//2,2*j+s%2) for (i,j),ds in zip(P,credits)
                       for s,num in enumerate(ds) for _ in range(num)]
                m=[v for _,one,zero in rows for v in (zero,one)]
                yield extra,losses,rows,terms,m


"""Upper bounds for minimum edge repairs using all coordinate slices."""
from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from time import process_time

HERE = Path(__file__).resolve().parent
SEVEN = {}
SIX = {}

@cache
def small_cube(n):
    faces = [(x,i,j) for i,j in combinations(range(n),2) for x in range(1<<n)
             if x & ((1<<i)|(1<<j))==0]
    cols = defaultdict(int)
    for f,(x,i,j) in enumerate(faces):
        for e in [(x,i),(x^(1<<j),i),(x,j),(x^(1<<i),j)]:
            cols[e] |= 1<<f
    generators = sorted(set(cols.values()))
    seen = {0}
    layer = {0}
    depth = 0
    costs = {}
    while layer:
        for d in {s.bit_count() for s in layer}:
            costs[d] = depth
        following = {s^g for s in layer for g in generators} - seen
        seen.update(following)
        layer = following
        depth += 1
    assert len(seen) == 1 << (n*(1<<(n-1)) - (1<<n) + 1)
    return costs

@cache
def max_shore(n,length):
    # Exact cubical edge-isoperimetric minimum at each cardinality.
    return max(k for k in range((1<<(n-1))+1)
               if n*k-2*sum(j.bit_count() for j in range(k))<=length)

def rows(n,d):
    horizontal = n-1
    options = []
    for v in range(d+1):
        for a in range(1+(d-v)//2):
            b = d-a-v
            if b-a > (n-2)*v:
                continue
            lo,hi = cost(horizontal,a),cost(horizontal,b)
            if lo is None or hi is None:
                continue
            upper = min(2*lo+v,2*hi+v,lo+hi+max_shore(horizontal,lo+hi+v))
            if n%2==0:
                upper -= (upper-d)%2
            options.append((v,a,b,upper))
    return options

def all_axis_bound(n,d,options):
    # The least crossing count in any actual arrangement is at most 2d/n.
    ceiling = max((row[-1] for row in options if n*row[0]<=2*d),default=-1)
    # If all occupied squares had a common corner, the direction pairs there
    # would form a cut on K_n by three-cube parity, of size at most floor(n²/4).
    need_split = d > n*n//4
    for lower in range(ceiling, -1, -1):
        types = set((v, bool(a)) for v,a,b,u in options if u>=lower)
        totals = {(0,False)}
        for _ in range(n):
            totals = {(x+v,split or both) for x,split in totals for v,both in types
                      if x+v<=2*d}
        if (2*d,True) in totals or (not need_split and (2*d,False) in totals):
            return lower
    return None

@cache
def cost(n,d):
    if d==0:
        return 0
    if d<n-1 or (n%2==1 and d%2==1) or d > (n*(n-1)//2)*(1<<(n-2)):
        return None
    if n<=4:
        return small_cube(n).get(d)
    if n==6 and d in SIX:
        return SIX[d]
    if n==7 and d in SEVEN:
        return SEVEN[d]
    return all_axis_bound(n,d,rows(n,d))

"""Physical edge input, square counts, and minimum vertex covers for the witnesses."""
import json
from itertools import combinations
from pathlib import Path

P=Path(__file__).resolve().parent/'source'
def local_facet(side,index):
    original={tuple(map(int,r.split())) for r in (P/'one-square.edges').read_bytes().splitlines()}
    g={(a%128,b%128) for a,b in original if a//128==b//128==side}
    add,drop=json.loads((P/f'facet-{side}.json').read_bytes())[index]
    edits=[{(e//8,(e//8)^(1<<(e%8))) for e in ids} for ids in (add,drop)]
    assert len(g)==299 and not (g&edits[0]) and edits[1]<=g
    return (g-edits[1])|edits[0]

def hist(g,n=8):
    assert all(0<=a<b<(1<<n) and (a^b).bit_count()==1 for a,b in g)
    counts=[0]*5
    for i,j in combinations(range(n),2):
        p,q=1<<i,1<<j
        for x in range(1<<n):
            if x&(p|q):continue
            counts[sum(e in g for e in [(x,x+p),(x,x+q),(x+p,x+p+q),(x+q,x+p+q)])]+=1
    return counts

def optimum(a,b):
    adj={x:[] for x in range(128) if x.bit_count()%2==0}
    for u,v in sorted(a&b):
        if u not in adj:u,v=v,u
        adj[u].append(v)
    for neighbors in adj.values():neighbors.sort()
    right={};left={}
    def augment(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in right or augment(right[y],seen):
                left[x]=y;right[y]=x;return True
        return False
    for u in adj:augment(u,set())
    reachable=set(adj)-left.keys(); frontier=list(reachable);right_reached=set()
    while frontier:
        for y in adj[frontier.pop()]:
            if y in right_reached:continue
            right_reached.add(y)
            if y in right and right[y] not in reachable:
                reachable.add(right[y]);frontier.append(right[y])
    C=reachable|{v for v in range(128) if v.bit_count()%2 and v not in right_reached}
    assert len(C)==128-len(right) and all(not(x in C and y in C) for x,y in a&b)
    return (a|{(x+128,y+128) for x,y in b}|{(x,x+128) for x in C},len(right))

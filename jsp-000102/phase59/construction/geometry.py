"""Independent integer arithmetic for seven-cube square prices."""
import json
from itertools import combinations
from pathlib import Path

HERE=Path(__file__).resolve().parent
SEEDS=HERE/"source"


def edge_list(n):
    return [(x,x^(1<<i)) for x in range(1<<n) for i in range(n) if not x>>i&1]


def all_squares(n,edges):
    ids={e:i for i,e in enumerate(edges)}
    groups=[]
    for x in range(1<<n):
        for i,j in combinations(range(n),2):
            a,b=1<<i,1<<j
            if x&(a|b):
                continue
            groups.append([ids[x,x+a],ids[x,x+b],ids[x+a,x+a+b],ids[x+b,x+a+b]])
    return groups


def inputs(side,index):
    raw={tuple(map(int,row.split())) for row in (SEEDS/"one-square.edges").read_text().splitlines()}
    R={a for a,b in raw if a^b==128}-{39}
    assert len(R)==84
    base=[{(a%128,b%128) for a,b in raw if a//128==b//128==s} for s in range(2)]
    add,drop=json.loads((SEEDS/f"facet-{side}.json").read_text())[index]
    edits=[{(v//8,v//8^(1<<(v%8))) for v in group} for group in (add,drop)]
    assert not edits[0]&base[side] and edits[1]<=base[side]
    return ((base[side]-edits[1]) | edits[0],base[side^1],R)


def graph(fixed,partner,C,side):
    paired=partner-{e for e in fixed if e[0] in C and e[1] in C}
    layers=[fixed,paired] if side==0 else [paired,fixed]
    return ({(x+128*s,y+128*s) for s,g in enumerate(layers) for x,y in g}|
            {(x,x+128) for x in C})


def family_bound(fixed,R,prices,denominator,max_removed):
    edges=edge_list(7)
    faces=all_squares(7,edges)
    load=[0]*len(edges)
    assert len({i for i,w in prices})==len(prices)
    for i,w in prices:
        assert w>0 and 0<=i<len(faces)
        for e in faces[i]:
            load[e]+=w
    rem=[max(denominator-z,0) for z in load]
    star={x:[] for x in range(128)}
    base=3*sum(w for i,w in prices)
    for (x,y),r in zip(edges,rem):
        if (x,y) not in fixed or x not in R or y not in R:
            base+=r
        if (x,y) in fixed:
            if x in R:star[y].append(r)
            if y in R:star[x].append(r)
    losses=sorted((sum(star[v]) for v in R),reverse=True)
    out=[]
    for t in range(max_removed+1):
        gains=sorted(sum(sorted(star[v],reverse=True)[t:]) for v in range(128) if v not in R)
        cap=base+sum(losses[:t])-sum(gains[:t+1])
        out.append(cap//denominator)
    return out


def verify_graph(actual):
    edges=edge_list(8)
    assert actual<=set(edges)
    h=[0]*5
    for sq in all_squares(8,edges):
        h[sum(edges[e] in actual for e in sq)]+=1
    return h

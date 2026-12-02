import gzip,json
from itertools import combinations
from collections import defaultdict,Counter
from pathlib import Path
from stacks import read
P=Path(__file__).resolve().parent
ES=[(x,x^(1<<d)) for x in range(128) for d in range(7) if not x>>d&1]
ID={e:i for i,e in enumerate(ES)}
SQ=[]
for x in range(128):
    for i,j in combinations(range(7),2):
        a,b=1<<i,1<<j
        if x&(a|b):continue
        SQ.append([ID[x,x+a],ID[x,x+b],ID[x+a,x+a+b],ID[x+b,x+a+b]])
INC=[[] for _ in ES]
for f,Q in enumerate(SQ):
    for e in Q:INC[e].append(f)
# Base-four digits count axes and lower light-face incidences without carrying in any pair.
SIG=[]
for x,y in ES:
    d=(x^y).bit_length()-1
    SIG.append((1<<(2*d))+sum(1<<(14+2*i) for i in range(6) if i!=d and not x>>i&1))

def neighbors(G):
    on={ID[e] for e in G};occ=[len(on.intersection(q)) for q in SQ]
    off=[i for i in range(448) if i not in on and sum(occ[q]==3 for q in INC[i])<=2]
    f3={i:[set(SQ[q])-{i} for q in INC[i] if occ[q]==3] for i in off}
    key=defaultdict(list)
    for a,b in combinations(sorted(on),2):key[SIG[a]+SIG[b]].append((a,b))
    result=[]
    for e in off:
        for a in sorted(on):
            if SIG[a]!=SIG[e]:continue
            if all(a in f for f in f3[e]):result.append(([a],[e]))
    for e,f in combinations(off,2):
        bl=f3[e]+f3[f]
        for a,b in key[SIG[e]+SIG[f]]:
            if not all(a in q or b in q for q in bl):continue
            qadd=set(INC[e])&set(INC[f])
            if any(all(z in (e,f) or (z in on and z!=a and z!=b) for z in SQ[q]) for q in qadd):continue
            result.append(([a,b],[e,f]))
    return result

if __name__=='__main__':
 import time
 gs,prs=read()
 sel=sorted({v for i,j,m,*_ in prs if m==52 for v in (i,j)})
 for k in sel[:6]:
    N=neighbors(gs[k]);print(k,len(N),Counter(len(a) for a,b in N))
 print(time.process_time())

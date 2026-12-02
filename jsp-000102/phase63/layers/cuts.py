"""Exact fixed-size edits of cut layers, and exact matching after all physical translations."""
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
import json,sys,time
P=Path(__file__).resolve().parent
ED=[(x,x|1<<d) for x in range(128) for d in range(7) if not x>>d&1]
IDX=dict(zip(ED,range(448)));DIR=[(x^y).bit_length()-1 for x,y in ED]
SQ=[[IDX[x,x|1<<i],IDX[x,x|1<<j],IDX[x|1<<i,x|1<<i|1<<j],IDX[x|1<<j,x|1<<j|1<<i]]
    for i,j in combinations(range(7),2) for x in range(128) if not x&(1<<i|1<<j)]
def read(name):
    return {tuple(map(int,s.split())) for s in (P/(name+'.edges')).read_bytes().splitlines()}
def decompose(G,axis):
    def drop(v):return (v&((1<<axis)-1))|((v>>(axis+1))<<axis)
    return [{IDX[drop(x),drop(y)] for x,y in G if (x>>axis&1)==(y>>axis&1)==b} for b in range(2)]
def family(W,limit):
    available=set(range(448))-W
    fills={};full=[]
    for q in SQ:
        miss=frozenset(set(q)-W)
        if not miss:full.append(set(q))
        else:fills.setdefault(miss,[]).append(W.intersection(q))
    out=set();numb={}
    for n in range(1+limit):
        used=[e for e in sorted(available) if len(fills.get(frozenset([e]),[]))<=n]
        before=len(out)
        for a in combinations(used,n):
            blocks=list(full)
            for k in range(1,n+1):
                for c in combinations(a,k):blocks+=fills.get(frozenset(c),[])
            def hit(todo,d):
                if not todo:
                    for extra in combinations(sorted(W-d),n-len(d)):
                        out.add((a,tuple(sorted(d|set(extra)))))
                elif len(d)<n:
                    for e in min(todo,key=len):
                        hit([b for b in todo if e not in b],d|{e})
            hit(blocks,set())
        numb[n]=len(out)-before
    return sorted(out),numb
def bank(g):
    w=[0]*7
    for e in g:
        x,y=ED[e];w[DIR[e]]|=1<<((y if x.bit_count()&1 else x)&63)
    return w
def join(L,U,axis,t):
    U={IDX[tuple(sorted((ED[e][0]^t,ED[e][1]^t)))] for e in U}
    common=L&U;adj={v:[] for v in range(128) if not v.bit_count()%2}
    for e in sorted(common):
        x,y=ED[e]
        if x not in adj:x,y=y,x
        adj[x].append(y)
    right={}
    def aug(x,visited):
        for y in adj[x]:
            if y in visited:continue
            visited.add(y)
            if y not in right or aug(right[y],visited):right[y]=x;return True
        return False
    for v in adj:aug(v,set())
    seen=set(adj)-set(right.values());odd=set();q=list(seen)
    while q:
        for v in adj[q.pop()]:
            if v in odd:continue
            odd.add(v)
            if v in right and right[v] not in seen:seen.add(right[v]);q.append(right[v])
    C=seen|{x for x in range(128) if x.bit_count()&1 and x not in odd}
    assert len(C)==128-len(right) and not any(x in C and y in C for x,y in map(ED.__getitem__,common))
    def lift(x):return (x&((1<<axis)-1))|((x>>axis)<<(axis+1))
    G={(lift(x)+(b<<axis),lift(y)+(b<<axis)) for b,V in enumerate((L,U)) for x,y in map(ED.__getitem__,V)}
    return G|{(lift(x),lift(x)+(1<<axis)) for x in C}
def phase(record):
    start=time.monotonic();cpu=time.process_time();G=read('one');rows=[]
    for axis in (0,2,3,4,5,6):
        W=decompose(G,axis);tables=[];spectra=[];edits=[]
        for g in W:
            fs,counts=family(g,3);tables.append(counts);edits.append(fs)
            gs=[g-set(d)|set(a) for a,d in fs]
            assert all(not any(set(q)<=layer for q in SQ) for layer in gs)
            spectra.append([list(map(int.bit_count,bank(layer))) for layer in gs])
        all_perms=sum(sorted(x+y for x,y in zip(l,p))==[85]*6+[88]
                      for l in spectra[0] for u in spectra[1] for p in permutations(u))
        assert not all_perms
        rows.append(dict(axis=axis,shores=list(map(len,W)),frontiers=tables,spectra=spectra,
                         edits=edits,any_heavy_axis_permutations=all_perms))
    out=json.loads(json.dumps(dict(rows=rows)));fn=P/'cut-scan.json'
    if record:
        fn.write_text(json.dumps(dict(checked=out,cpu=time.process_time()-cpu,elapsed=time.monotonic()-start),indent=1)+'\n')
    else:
        assert out==json.loads(fn.read_bytes())['checked']
    print([(r['axis'],r['frontiers']) for r in rows])
if __name__=='__main__':phase('--record' in sys.argv)

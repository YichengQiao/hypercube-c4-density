"""Physical search for 682 in the proven family with independently edited partners."""
from pathlib import Path
from itertools import combinations
import json
import time
import resource
from geometry import inputs,graph,verify_graph
HERE=Path(__file__).resolve().parent
def run(record):
    best=set(tuple(map(int,l.split())) for l in (HERE/'winner.edges').read_bytes().splitlines())
    seen=0;winner=None;rec=[];nboards=0
    layers=[[inputs(s,i)[0] for i in range(n)] for s,n in enumerate((46,87))]
    R=inputs(0,0)[2];O=sorted(set(range(128))-R)
    for i,L in enumerate(layers[0]):
      for j,U in enumerate(layers[1]):
        if i==j==0:continue
        adm=[]
        common=L&U
        baseline=[(a,b) for a,b in common if a in R and b in R]
        degrees={}
        for v,w in baseline:
            for x in (v,w):degrees[x]=degrees.get(x,0)+1
        # At most two common conflicts is sufficient to tie or beat 681.
        # Only a single reference vertex may be released.
        if len(baseline)>2+max(degrees.values(),default=0):continue
        seen+=1
        degree={v:set() for v in O}
        for v,w in common:
            if v in degree:degree[v].add(w)
            if w in degree:degree[w].add(v)
        cross_degree={v:len(degree[v]&R) for v in O}
        def accept(C,k):
            nonlocal best,winner
            if k>2:return
            n=683-k
            if not adm or n>adm[0]:adm[:]=[n,1]
            elif n==adm[0]:adm[1]+=1
            if n>len(best):
                side=0 if i else 1
                best=graph(L,U,C,0) if i else graph(U,L,C,1)
                assert len(best)==n and verify_graph(best)[4]==0
                winner=[i,j,side,sorted(C)]
        for a in O:
            accept(R|{a},len(baseline)+cross_degree[a])
        for v in sorted(R):
            floor=len(baseline)-degrees.get(v,0)
            if floor>2:continue
            possible=[(w,cross_degree[w]-(v in degree[w])) for w in O if cross_degree[w]-(v in degree[w])<=2-floor]
            for (x,dx),(y,dy) in combinations(possible,2):
                val=floor+dx+dy+(y in degree[x])
                if val<=2:accept((R-{v})|{x,y},val)
        if adm:
            rec.append([i,j,*adm])
    h=verify_graph(best)
    facts=dict(pairs=len(layers[0])*len(layers[1])-1,passed_prefilter=seen,
               at_least681=rec,winner=winner,best=len(best),hist=h)
    path=HERE/'partners.json'
    if record:
        path.write_text(json.dumps(dict(checked=facts,cpu=time.process_time(),peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
        if winner:(HERE/'partners.edges').write_text(''.join(f'{x} {y}\n' for x,y in sorted(best)))
    else:
        assert json.loads(path.read_bytes())['checked']==facts
        if winner:assert {tuple(map(int,l.split())) for l in (HERE/'partners.edges').read_bytes().splitlines()}==best
    print(len(best),len(rec),len(layers[0])*len(layers[1])-1,seen,time.process_time(),str(winner)[:25],h)
if __name__=='__main__':
    import sys
    run('--record' in sys.argv)

"""Count exact dimension-two translational stabilizers of admissible Q7 hole masks."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,permutations
from math import comb
from pathlib import Path
import json,sys,time
HERE=Path(__file__).resolve().parent
def period_groups():
    groups={}
    for a,b in combinations(range(1,128),2):
        H=tuple(sorted((a,b,a^b)))
        if H[0]!=a or H[1]!=b:continue
        weights=tuple(sorted(v.bit_count() for v in H))
        if weights[0]>=3:groups.setdefault(weights,[]).append((0,*H))
    return groups
def maps(H):
    P=set(H);reps=sorted({min(x^h for h in H) for x in range(128)})
    locate=[reps.index(min(x^h for h in H)) for x in range(128)]
    assert len(reps)==32 and all(locate[x^y]==(locate[x]^locate[y]) for x in reps for y in range(128))
    group=[];images=set()
    for axes in permutations(range(7)):
        def move(x):return sum(((x>>d)&1)<<axes[d] for d in range(7))
        image=tuple(sorted(move(h) for h in H));images.add(image)
        if image==H:group.append(tuple(locate[move(x)] for x in reps))
    assert len(set(group))==len(group)
    return group,images,[locate[1<<d] for d in range(7)]
@lru_cache(None)
def coeff(cycles,k):
    tab=[1]+[0]*k
    for n in cycles:
        for i in range(k,n-1,-1):tab[i]+=tab[i-n]
    return tab[-1]
def fixed(permutation,k):
    visited=set();lengths=[]
    for i in range(len(permutation)):
        if i in visited:continue
        j=i;n=0
        while j not in visited:
            visited.add(j);n+=1;j=permutation[j]
        assert j==i;lengths.append(n)
    return coeff(tuple(sorted(lengths)),k)
def index_pairs(v):
    lag={};rep=[]
    for x in range(32):
        if x in lag:continue
        lag[x]=lag[x^v]=len(rep);rep.append(x)
    return rep,lag
def burnside(Ls):
    alln=bad=0;pair={v:index_pairs(v) for v in range(1,32)}
    for L in Ls:
        vs=[v for v in range(1,32) if L[v]==v]
        for t in range(32):
            A=[y^t for y in L];alln+=fixed(A,10)
            for v in vs:
                reps,idx=pair[v];bad+=fixed([idx[A[x]] for x in reps],5)
    den=len(Ls)*32
    assert alln%den==bad%den==0
    return dict(affine_group=den,all_orbits=alln//den,higher_orbits=bad//den,exact_orbits=(alln-bad)//den,
                burnside_sums=[alln,bad])
def run(record):
    start=time.process_time();groups=period_groups();out=[]
    for weights,Gs in sorted(groups.items()):
        rep=min(Gs);L,images,axes=maps(rep)
        assert images==set(Gs) and len(Gs)*len(L)==5040
        result=burnside(L)
        out.append(dict(weights=list(weights),space=list(rep),physical_axes=axes,spaces=len(Gs),**result))
    exact=comb(32,10)-31*comb(16,5);ng=sum(r['spaces'] for r in out)
    facts=dict(quotient_subsets=comb(32,10),quotient_higher=31*comb(16,5),exact_per_space=exact,
               total_spaces=ng,total_exact_labelled=ng*exact,total_exact_orbits=sum(r['exact_orbits'] for r in out),classes=out)
    dest=HERE/'count.json'
    if record:dest.write_text(json.dumps(dict(checked=facts,cpu=round(time.process_time()-start,3)),indent=1)+'\n')
    else:assert facts==json.loads(dest.read_bytes())['checked']
    print(facts['total_exact_labelled'],facts['total_exact_orbits'],[r['exact_orbits'] for r in out],round(time.process_time()-start,3))
if __name__=='__main__':run('--record' in sys.argv)

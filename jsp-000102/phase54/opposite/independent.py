"""Independent exact check by rooted Q6 isometry and separate availability of each transverse cell."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,permutations
from pathlib import Path
import json,resource,sys,time

HERE=Path(__file__).resolve().parent
DATA=HERE.parents[1]/'phase53/price/physical.json'

@lru_cache(None)
def edges(n):
    return tuple((x,i) for i in range(n) for x in range(1<<n) if not x>>i&1)
@lru_cache(None)
def ids(n):
    return {e:j for j,e in enumerate(edges(n))}
def eid(n,x,i):
    return ids(n)[x&~(1<<i),i]
def on(w,i):return (w>>i)&1
def support(w):
    while w:
        bit=w&-w;w^=bit;yield bit.bit_length()-1
def lift(w,seq):return sum(1<<seq[k] for k in support(w))
def read(w,seq):return sum(on(w,j)<<k for k,j in enumerate(seq))

@lru_cache(None)
def geometry(n,normals):
    free=[i for i in range(n) if i not in normals]
    out=[]
    for f in range(1<<len(normals)):
        # binary digits with first prescribed direction the most significant.
        t=sum(on(f,len(normals)-1-j)<<i for j,i in enumerate(normals))
        vs=tuple(t^sum(on(x,j)<<i for j,i in enumerate(free)) for x in range(1<<len(free)))
        ep=tuple(eid(n,vs[x],free[j]) for x,j in edges(len(free)))
        out.append((vs,ep))
    return out

def sections(k):
    return [z for normals in combinations(range(7),7-k) for z in geometry(7,normals)]

@lru_cache(None)
def invariants(w):
    used=[[on(w,eid(6,x,i)) for i in range(6)] for x in range(64)]
    degree=[sum(v) for v in used]
    ax=tuple(tuple(sorted((used[x][i],min(degree[x],degree[x^1<<i]),max(degree[x],degree[x^1<<i])) for x in range(64) if not on(x,i))) for i in range(6))
    # The common ordering makes local colors transport across isometric words.
    ranks=[sorted(set(ax)).index(y) for y in ax]
    colors=[tuple(sorted((ranks[i],used[x][i],degree[x^1<<i]) for i in range(6))) for x in range(64)]
    return ax,colors

@lru_cache(None)
def permutations_for(a,b):
    return [p for p in permutations(range(6)) if all(a[i]==b[j] for i,j in enumerate(p))]

@lru_cache(None)
def vmap(p):
    return tuple(sum(on(x,i)<<j for i,j in enumerate(p)) for x in range(64))

@lru_cache(None)
def mapping(p,t):
    vs=tuple(y^t for y in vmap(p)); es=tuple(eid(6,vs[x],p[i]) for x,i in edges(6))
    return vs,es

@lru_cache(None)
def isos(w,target):
    a,col=invariants(w);b,other=invariants(target)
    if sorted(a)!=sorted(b):return ()
    freq=Counter(col);x=min(range(64),key=lambda v:freq[col[v]])
    answers=[]
    for p in permutations_for(a,b):
        f=vmap(p)
        for y in range(64):
            if col[x]!=other[y]:continue
            t=f[x]^y
            if all(col[z]==other[f[z]^t] for z in range(64)):
                m=mapping(p,t)
                if lift(w,m[1])==target:answers.append(m)
    return tuple(answers)

def prototypes(words,cells):
    raw=defaultdict(set)
    for w in words:
        for j,(vs,ep) in enumerate(cells):
            raw[read(w,ep)].add((read(w,[eid(7,x,j//2) for x in vs]),read(w,cells[j^1][1])))
    return raw

def neighbors(w,B,T):
    ans=0
    for e in support(B&T):
        x,i=edges(7)[e];y=x^1<<i
        if on(w,x):ans|=1<<y
        if on(w,y):ans|=1<<x
    return ans

def square_test(b,t,v):
    def has(x,i):
        if i==7:return on(v,x&127)
        return on(t if x>=128 else b,eid(7,x&127,i))
    return sum(all((has(x,i),has(x^1<<j,i),has(x,j),has(x^1<<i,j))) for i,j in combinations(range(8),2) for x in range(256) if not x&(1<<i|1<<j))

def verify():
    D=json.loads(DATA.read_bytes());claimed=json.loads((HERE/'opposite.json').read_bytes())['checked']
    words=[int(w,16) for w in D['words']]; S=sections(6); E=sections(5); raw=prototypes(words,S)
    for k,cs in [(5,E),(6,S)]:
        for (v,e),old in zip(cs,D[str(k)]['cells'],strict=True):
            assert v==tuple(old['vertices']) and e==tuple(old['edges'])
    @lru_cache(None)
    def extensions(h):
        pairs=set()
        for w,opts in raw.items():
            for vm,em in isos(w,h):
                pairs.update((lift(v,vm),lift(t,em)) for v,t in opts)
        assert pairs
        return pairs
    summary=[]
    for r,(b,claim) in enumerate(zip(words,claimed,strict=True)):
        grids=[]
        for k,cells in [(6,S),(5,E)]:
            for vs,ep in cells:
                domain=D[str(k)]['domains'][hex(read(b,ep))]
                bytop=defaultdict(set)
                for vsraw,eraw in domain:bytop[int(eraw,16)].add(lift(int(vsraw,16),vs))
                grids.append((sum(1<<x for x in vs),ep,bytop))
        boards=defaultdict(set)
        for g,(vs,ep) in enumerate(S):
            for t,opts in grids[g][2].items():
                for arm,far in extensions(t):
                    big=lift(t,ep)|lift(arm,tuple(eid(7,x,g//2) for x in vs))|lift(far,S[g^1][1])
                    boards[big].update((g,x) for x in opts)
        cap=-1; realizable=0; pairs=0
        for top,seeds in boards.items():
            opt=[opts.get(read(top,ep),()) for _,ep,opts in grids]
            # Every selected anchor must agree with the source domains.
            assert seeds=={(j,v) for j,vs in enumerate(opt[:14]) for v in vs}
            for j,v in seeds:
                forbidden=neighbors(v,b,top);vm=grids[j][0]
                if v&forbidden:continue
                realizable+=1
                def feasible(g,y):
                    return not (((v^y)&vm&grids[g][0]) or y&forbidden or y&neighbors(y,b,top))
                for g,opts in enumerate(opt[:14]):
                    if g!=j:pairs+=sum(feasible(g,y) for y in opts)
                cap=max(cap,sum(any(feasible(g,y) for y in opts) for g,opts in enumerate(opt[14:],14)))
        [(entry)]=claim['frontier'];top=int(entry['top'],16);v=int(entry['vertical'],16)
        hits=[(v&m) in lookup.get(read(top,ep),()) for m,ep,lookup in grids]
        assert top in boards and sum(hits[:14])==entry['actual_lateral']==1
        assert square_test(b,top,v)==0 and entry['eligible']==sum(hits[14:])==cap
        assert pairs==0 and len(boards)==claim['candidate_tops']
        summary.append([len(boards),realizable,pairs,cap])
    return summary

if __name__=='__main__':
    st=time.monotonic();out=verify()
    cost=dict(cpu_s=round(time.process_time(),3),wall_s=round(time.monotonic()-st,3),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    path=HERE/'independent.json'
    if '--record' in sys.argv:path.write_text(json.dumps(dict(columns=['candidate_tops','clean_anchors','ordered_anchor_pairs','individual_upper_and_attained'],checked=out,cost=cost),indent=1)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==out
    print(out,cost)

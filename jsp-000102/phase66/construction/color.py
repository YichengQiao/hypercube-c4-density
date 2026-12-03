"""Color every singleton of a multiplicity map using the six faces around each Q7 edge."""
from pathlib import Path
import sys,json,itertools
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parents[1]/'phase65/construction'))
from board import ED,SQUARES,source,glue,describe
def color(ds,ps):
    _,_,r=source()
    for e in ds:r[e]-=1
    for e in ps:r[e]+=1
    assert all(0<=v<=2 for v in r)
    single={i for i,x in enumerate(r) if x==1};both={ED[i] for i,x in enumerate(r) if x==2}
    groups=[];seen={};adj={i:[] for i in single};clauses=[]
    for q in SQUARES:
        if all(r[e] for e in q):
            v=[e for e in q if r[e]==1];assert len(v)>=2
            clauses.append(v)
            if len(v)==2:
                a,b=v;adj[a].append(b);adj[b].append(a)
    for e in sorted(single):
        if e in seen:continue
        group=[set(),set()];groups.append(group);todo=[(e,0)]
        while todo:
            x,c=todo.pop()
            if x in seen:
                if seen[x]!=c:return
                continue
            group[c].add(x);seen[x]=c;todo.extend((y,1-c) for y in adj[x])
    for rest in itertools.product([0,1],repeat=len(groups)-1):
        low=set().union(*(g[c] for g,c in zip(groups,(0,*rest))))
        if any(all(i in low for i in f) or all(i not in low for i in f) for f in clauses):continue
        a=both|{ED[i] for i in low};b=both|{ED[i] for i in single-low}
        assert describe(a,7)['squares'][4]==describe(b,7)['squares'][4]==0
        yield a,b

def inspect(path):
    out=[]
    for line in path.read_text().splitlines():
        if not line.startswith('W '):continue
        a,b=line.split('/');k,h,*ds=map(int,a.split()[1:]);ps=list(map(int,b.split()))
        for L,U in color(ds,ps):
            g,nu=glue(L,U);quality=describe(g,8)
            assert quality['squares'][4]==0
            out.append(dict(k=k,heavy=h,demoted=ds,promoted=ps,l=len(L),u=len(U),matching=nu,graph=quality))
    return out

if __name__=='__main__':print(json.dumps(inspect(Path(sys.argv[1])),indent=1))

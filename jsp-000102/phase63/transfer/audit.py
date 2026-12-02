"""Independent orbit coverage, physical parallel faces and integral Farkas replay."""
import argparse,gzip,json,time,sys
from itertools import combinations,permutations,product
from functools import lru_cache
from collections import Counter
from pathlib import Path
D=Path(__file__).resolve().parent
def flipperm(p,x):
    return sum(((x>>j)&1)<<k for j,k in enumerate(p))
def cover(charts):
    byspace={}
    for i,(w,m,p,c) in enumerate(charts):byspace.setdefault(tuple(p),[]).append((int(w,16),m))
    perms=[bytes(flipperm(p,x) for x in range(128)) for p in permutations(range(7))]
    seen=set();total=0
    for P,rows in byspace.items():
        assert len(set(P))==8 and 0 in P and all(x^y in P for x in P for y in P)
        fiber={};stab=[]
        for p in perms:
            image=tuple(sorted(p[x] for x in P));fiber[image]=True
            if image==P:stab.append(p)
        assert not seen.intersection(fiber);seen.update(fiber)
        roots=sorted({min(x^p for p in P) for x in range(128)})
        assert len(roots)==16
        root=lambda x:min(x^p for p in P)
        maps=set(tuple(roots.index(root(p[x]^v)) for x in roots) for p in stab for v in roots)
        done=set()
        for m,n in rows:
            assert m.bit_count()==40
            assert tuple(x for x in range(128) if all(((m>>v)^(m>>(v^x)))&1==0 for v in range(128)))==P
            ids=[j for j,x in enumerate(roots) if m>>x&1]
            assert len(ids)==5
            orbit={sum(1<<f[j] for j in ids) for f in maps}
            assert not done.intersection(orbit) and n==len(orbit)*len(fiber)
            done.update(orbit);total+=n
        assert len(done)==4368
    # Count ordered independent triples and divide by ordered bases per space.
    assert len(seen)==(127*126*124)//(7*6*4)==11811 and total==51590448
    return len(byspace),len(charts),total
@lru_cache(None)
def caps(d):
    if d==1:return [1,2,2,2]
    if d==2:return [4]+[6]*15
    out=[None]*(1<<(1<<d))
    perms=[list(flipperm(p,x) for x in range(1<<d)) for p in permutations(range(d))]
    for u,(b,_,_),_ in json.loads((D/f"d{d}.json").read_bytes())["rows"]:
        bits=[i for i in range(1<<d) if u>>i&1]
        for p in perms:
            ys=[p[i] for i in bits]
            for t in range(1<<d):
                idx=sum(1<<(v^t) for v in ys)
                assert out[idx] in (b,None);out[idx]=b
    assert None not in out
    return out
@lru_cache(None)
def cells(a):
    return tuple(tuple(v for v in range(128) if v&(127^a)==r) for r in range(128) if r&a==0)
def projected(m,vs):
    return sum(((m>>x)&1)<<j for j,x in enumerate(vs))
def screen(i,m,row):
    d,axes,t=row
    if d:
        assert axes.bit_count()==d
        b=sum(caps(d)[projected(m,vs)] for vs in cells(axes))
        assert b==t<85*d
    else:
        slack=min(sum(caps(a.bit_count())[projected(m,vs)] for vs in cells(a))-85*a.bit_count()
                  for a in range(1,128) if a.bit_count()<=4)
        assert slack==t>=0
def matrix(row,m,p,dest):
    # Key physical slots by direction and smaller endpoint. No sorted solver variables needed.
    def slot(k,x):return (k,x&~(1<<k))
    def orbit(k,x):return tuple(sorted({slot(k,x^v) for v in p}))
    orbs=sorted({orbit(k,x) for x in range(128) for k in range(7)})
    assert len(orbs)==56 and all(len(o)==8 for o in orbs)
    ids={s:j for j,o in enumerate(orbs) for s in o}
    boxes=[(0,8*(1+int(bool((m>>x|m>>(x^(1<<k)))&1)))) for ((k,x),*_) in orbs]
    co=Counter();rhs=0;rows=[];bycol={};sources=[]
    for key,w in row["terms"]:
        assert type(w)==int and w>0;dim,a,v=key;r=Counter()
        if dim==0:
            for j,o in enumerate(orbs):
                if o[0][0]==a:r[j]=v
            assert v in [-1,1];b=85*v
        else:
            assert dim==a.bit_count() and not v&a
            vs=next(z for z in cells(a) if z[0]==v)
            hm=projected(m,vs);h=hm.bit_count()
            b=8*(caps(dim)[hm] if dim<=4 else min(112,100+h) if dim==5 else min(264,240+h))
            for k in range(7):
                if a>>k&1:
                    for x in vs:
                        if not x>>k&1:r[ids[k,x]]+=1
        rhs+=w*b
        for j,c in r.items():
            co[j]+=c*w;bycol.setdefault(j,[]).append(c*w)
        rows.append([b,w,*[v for pair in sorted(r.items()) for v in pair]])
    gap=sum(min(c*boxes[j][0],c*boxes[j][1]) for j,c in co.items())-rhs
    assert gap==row["gap"]>0
    if dest:
        dest.mkdir(exist_ok=True,parents=True)
        gs=[[j,*boxes[j],*cs] for j,cs in sorted(bycol.items())]
        for f,records in (("rows.txt",rows),("groups.txt",gs)):
            (dest/f).write_bytes(b"".join((" ".join(map(str,s))+"\n").encode() for s in records))
        name="PeriodCase"+str(row["id"])
        source=(D.parents[1]/"phase62/envelope/MatrixCase.txt").read_text(encoding="utf8").replace("CaseName",name)
        (dest/(name+".lean")).write_bytes(source.encode())
    return gap
def main():
    p=argparse.ArgumentParser();p.add_argument("--export",type=Path);a=p.parse_args()
    t=time.process_time();charts=json.loads(gzip.decompress((D/"periods.json.gz").read_bytes()))["charts"]
    sizes=cover(charts);ledger=json.loads((D/"screen.json").read_bytes())["rows"]
    assert len(ledger)==len(charts);free=set();survive=set()
    for i,(s,(ms,w,g,tags)) in enumerate(zip(ledger,charts)):
        screen(i,int(ms,16),s)
        if s[0]==0:free.add(i)
    records=json.loads((D/"dual.json").read_bytes())
    removed=set()
    for row in records:
        i=row["id"];assert i in free and i not in removed;removed.add(i)
        m,n,g,tags=charts[i];matrix(row,int(m,16),g,a.export/f"case{i}" if a.export else None)
    survive=free-removed
    print("spaces, charts, labelled:",sizes,"parallel survivors",len(free),"integer certificates",len(removed),"open",sorted(survive),"labelled",sum(charts[i][1] for i in survive),"CPU",round(time.process_time()-t,3))
if __name__=="__main__":main()

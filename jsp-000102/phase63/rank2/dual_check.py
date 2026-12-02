"""Rebuild sparse physical rows independently; verify each Farkas vector with integers."""
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,permutations
import gzip,json,time,argparse,sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/"transfer"))
from audit import caps
def local_veto():
    bad=set()
    for f in sorted(D.glob("price10-*.json")):
        for m,n,k,result in json.loads(f.read_bytes())["rows"]:
            if result[0]!="NONE":continue
            base=tuple(x for x in range(32) if m>>x&1);o=set()
            for p in permutations(range(5)):
                move=[sum(((x>>i)&1)<<j for i,j in enumerate(p)) for x in base]
                for t in range(32):o.add(sum(1<<(x^t) for x in move))
            assert len(o)==n and not o.intersection(bad)
            bad.update(o)
    assert len(bad)==91440
    return bad
class Physical:
    def __init__(self,g):
        p=g["space"];axes=g["physical_axes"]
        self.q=[0]*128
        for x in range(128):
            for j,t in enumerate(axes):
                if x>>j&1:self.q[x]^=t
        assert [x for x in range(128) if self.q[x]==0]==p
        def orb(j,x):return tuple(sorted({(x^t)&~(1<<j) for t in p}))
        orbs=[(j,o) for j in range(7) for o in sorted({orb(j,x) for x in range(128)})]
        assert len(orbs)==112 and all(len(o)==4 for j,o in orbs)
        ids={(j,x):i for i,(j,o) in enumerate(orbs) for x in o}
        self.ends=[(self.q[o[0]],self.q[o[0]^(1<<j)]) for j,o in orbs]
        self.rows=[]
        for j in range(7):
            for sign in [1,-1]:
                self.rows.append((tuple((i,sign) for i,(d,o) in enumerate(orbs) if d==j),0,(85*sign,)))
        for dim in range(2,7):
            for ds in combinations(range(7),dim):
                a=sum(1<<j for j in ds);remain=127^a
                base=sorted({min((x^t)&remain for t in p) for x in range(128)})
                for v in base:
                    cell=[x for x in range(128) if x&remain==v]
                    coeff=Counter(ids[j,x] for x in cell for j in ds if x&(1<<j)==0)
                    self.rows.append((tuple(coeff.items()),dim,tuple(self.q[x] for x in cell)))
    @lru_cache(8192)
    def coeff(self,terms):
        cs=Counter()
        for j,w in terms:
            assert j>=0 and w>0
            for k,v in self.rows[j][0]:cs[k]+=w*v
        return tuple((k,c) for k,c in cs.items() if c<0)
    def gap(self,m,raw,tab,bad):
        terms=tuple(map(tuple,raw));assert len({j for j,w in terms})==len(terms)
        bits=tuple((m>>i)&1 for i in range(32));cost=0
        for j,w in terms:
            _,d,vertices=self.rows[j]
            if d==0:b=vertices[0]
            else:
                s=sum(bits[x]<<i for i,x in enumerate(vertices))
                if d<=4:u=tab[d][s]
                elif d==5:u=min(112,100+s.bit_count(),106 if s in bad else 112)
                else:u=min(264,240+s.bit_count())
                b=4*u
            cost+=w*b
        for k,c in self.coeff(terms):
            x,y=self.ends[k];cost-=c*4*(1+max(bits[x],bits[y]))
        return -cost
def load(f):return json.loads(gzip.decompress((D/f).read_bytes()))
def run(partial,save):
    t=time.process_time();groups=json.loads((D/"count.json").read_bytes())["checked"]["classes"]
    front=load("five.json.gz");integers=load("integer.json.gz");col={d:caps(d) for d in (2,3,4)};bad=local_veto()
    groups_done=[];out=[];sums=[];gw=0
    for i,g in enumerate(groups):
        path=D/f"dual-{i}.json.gz"
        if partial and not path.is_file():continue
        raw=load(path.name);allw={w:n for j,w,n in front if j==i};ints={w:n for j,w,n in integers if j==i}
        assert raw["group"]==i and len(allw)==raw["input"] and len(raw["certificates"])+raw["unresolved"]==len(allw)
        test=Physical(g);forbidden=set()
        for w,price,gap in raw["certificates"]:
            assert w in allw and w not in forbidden
            assert test.gap(int(w,16),price,col,bad)==gap>0
            forbidden.add(w)
        survivors=[[i,w,n] for w,n in ints.items() if w not in forbidden]
        gs=sum(n*g["spaces"] for _,_,n in survivors);gw+=gs
        out.extend(survivors);sums.append([i,len(allw),len(forbidden),len(ints),len(survivors),gs])
        groups_done.append(i);test.coeff.cache_clear()
    record={"groups":sums,"open_orbits":len(out),"open_labelled":gw,"cpu":round(time.process_time()-t,3)}
    if not partial:
        if save:
            (D/"dual-open.json.gz").write_bytes(gzip.compress(json.dumps(out,separators=(",",":")).encode(),mtime=0))
            (D/"dual-check.json").write_text(json.dumps(record,indent=2)+"\n")
        else:
            assert load("dual-open.json.gz")==out
            prior=json.loads((D/"dual-check.json").read_bytes())
            assert all(prior[k]==v for k,v in record.items() if k!="cpu")
    print(record,flush=True)
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--partial",action="store_true");ap.add_argument("--record",action="store_true");a=ap.parse_args();run(a.partial,a.record)

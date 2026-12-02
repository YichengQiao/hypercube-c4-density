"""Exact two-horizontal-layer capacities for a prescribed missing-crossing mask."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse,json,time,sys
HERE=Path(__file__).resolve().parent
if sys.platform=="win32":sys.path.insert(0,str(HERE.parents[2]/"proof/.deps"))
@lru_cache(None)
def geom(d):
    edges=[(x,x|1<<j) for j in range(d) for x in range(1<<d) if not x>>j&1]
    ix={e:k for k,e in enumerate(edges)}
    faces=[]
    for i,j in combinations(range(d),2):
        for x in range(1<<d):
            if x&((1<<i)|(1<<j)):continue
            a,b,c=x|1<<i,x|1<<j,x|1<<i|1<<j
            faces.append([ix[e] for e in ((x,a),(x,b),(a,c),(b,c))])
    return edges,faces
def maps(d):
    n=1<<d
    return [[x^1 for x in range(n)]]+[[x^(3<<i) if (x>>i^x>>(i+1))&1 else x for x in range(n)] for i in range(d-1)]
def images(m,move):
    return sum(1<<v for i,v in enumerate(move) if m>>i&1)
def orbits(d):
    seen={};gens=maps(d)
    for m in range(1<<(1<<d)):
        if m in seen:continue
        seen[m]=m;queue=[m]
        for v in queue:
            for p in gens:
                q=images(v,p)
                if q not in seen:seen[q]=m;queue.append(q)
    return seen
def model(d,m,k,vector=None):
    from pysat.card import CardEnc,EncType
    edges,faces=geom(d);n=len(edges)
    c=[[-(1+e+t*n) for e in f] for f in faces for t in (0,1)]
    c += [[-(1+i),-(1+n+i)] for i,(x,y) in enumerate(edges) if m>>x&1==0 and m>>y&1==0]
    counts=[(list(range(1,2*n+1)),k)] if vector is None else vector
    top=2*n
    for choices,goal in counts:
        card=CardEnc.atleast(choices,goal,top_id=top,encoding=EncType.totalizer)
        top=max(top,card.nv);c+=card.clauses
    return c
def cap(d,m,limit):
    from pysat.solvers import Glucose4
    edges,faces=geom(d);n=len(edges)
    proj=sum(bool((m>>x&1) or (m>>y&1)) for x,y in edges)
    upper=min(2*{2:3,3:9,4:24}[d],{2:9,3:24,4:56}[d]-(1<<d)+m.bit_count(),n+proj)
    calls=[]
    for k in range(upper,0,-1):
        with Glucose4(bootstrap_with=model(d,m,k)) as s:
            s.conf_budget(limit)
            out=s.solve_limited();calls.append(s.accum_stats()["conflicts"])
            if out is None:return None,calls
            if out:
                assignment=set(s.get_model());u=sum(1<<i for i in range(n) if i+1 in assignment)
                v=sum(1<<i for i in range(n) if n+i+1 in assignment)
                assert u.bit_count()+v.bit_count()==k
                return [k,u,v],calls
    raise AssertionError
def main():
    ap=argparse.ArgumentParser();ap.add_argument("d",type=int);ap.add_argument("--limit",type=int,default=3000);ap.add_argument("--number",type=int);ap.add_argument("--parity",action="store_true");args=ap.parse_args()
    reps=sorted(set(orbits(args.d).values()));mask=sum(1<<x for x in range(1<<args.d) if x.bit_count()%2)
    if args.parity:reps=[m for m in reps if not (m&mask) or not (m&~mask)]
    if args.number:reps=reps[:args.number]
    a=time.process_time();res=[]
    for m in reps:
        out,stats=cap(args.d,m,args.limit);res.append([m,out,stats])
    name=f"d{args.d}"+("-parity" if args.parity else "")+(f"-{args.number}" if args.number else "")
    path=HERE/(name+".json")
    path.write_text(json.dumps({"rows":res,"limit":args.limit,"cpu_s":round(time.process_time()-a,3)},separators=(",",":"))+"\n")
    print(len(reps),"optimal",sum(v is not None for _,v,_ in res),"CPU",time.process_time()-a,flush=True)
if __name__=="__main__":main()

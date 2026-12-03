"""Exact conditional matching bounds for a face of arbitrary free dimension."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import time
from verify import check,decode,compose,packing

HERE=Path(__file__).resolve().parent
def expand(x,ds):return sum((x>>j&1)<<d for j,d in enumerate(ds))

def board(original,axes,limit):
    outer=list(axes);inner=[d for d in range(8) if d not in axes];n=len(inner)
    X=1<<n;slots=1<<len(outer)
    pos=[[expand(z,outer)|expand(x,inner) for x in range(X)] for z in range(slots)]
    fixed={e for e in original if (e[0]^e[1]).bit_length()-1 in inner}
    edges=lambda n:[(x,x+(1<<d)) for d in range(n) for x in range(1<<n) if not (x>>d&1)]
    domains=[{(x,y) for x,y in edges(n) if (p[x],p[y]) in fixed} for p in pos]
    ordered=edges(len(outer));index={e:i for i,e in enumerate(ordered)}
    graphs=[domains[x]&domains[y] for x,y in ordered]
    squares=[]
    for i,j in combinations(range(len(outer)),2):
        a,b=1<<i,1<<j
        for z in range(slots):
            if not(z&(a|b)):
                squares.append(tuple(index[e] for e in ((z,z+a),(z,z+b),(z+a,z+a+b),(z+b,z+a+b))))
    @lru_cache(None)
    def maxset(r,forbid):
        g={e for e in graphs[r] if not((forbid>>e[0]|forbid>>e[1])&1)}
        s,matching=packing(g,n);mask=sum(1<<x for x in s)&~forbid
        assert mask.bit_count()+len(matching)==X-forbid.bit_count()
        return mask
    nodes=0;best=len(original);record=original;root=None
    def rec(bans,choice,bound):
        nonlocal nodes,best,record
        if bound<=best or nodes>=limit:return bound
        nodes+=1
        # A quick feasible realization from the maximizing channel sets.
        option=choice.copy()
        first=None;over=0
        for sq in squares:
            a,b,c,d=sq;common=option[a]&option[b]&option[c]&option[d]
            if common:
                if first is None:first=(sq,common&-common)
                option[d]^=common;over+=common.bit_count()
        if bound-over>best:
            record=fixed|{(pos[a][x],pos[b][x]) for (a,b),m in zip(ordered,option) for x in range(X) if m>>x&1}
            best=len(record);assert best==bound-over and check(record,8)["squares"][4]==0
        if best==bound:return best
        conflicts=[]
        for sq in squares:
            a,b,c,d=sq;live=choice[a]&choice[b]&choice[c]&choice[d]
            while live:
                site=live&-live;live^=site
                score=sum(choice[r].bit_count()-maxset(r,bans[r]|site).bit_count() for r in sq)
                conflicts.append((score,sq,site))
        conflicts.sort(reverse=True)
        # A single maximum matching in channel r avoids every charged location S_r
        # precisely if forbidding S_r decreases its independence number by |S_r|.
        # A missing charged location therefore consumes one distinct unit of deficit.
        charged=[0]*len(ordered);loss=0
        for score,sq,site in conflicts:
            if score<4:break
            if any(charged[r]&site for r in sq):continue
            if any(choice[r].bit_count()-maxset(r,bans[r]|charged[r]|site).bit_count()
                   !=(charged[r]|site).bit_count() for r in sq):continue
            loss+=1
            for r in sq:charged[r]|=site
            if bound-loss<=best:return best
        _,sq,site=conflicts[0]
        children=[]
        for r in sq:
            child=bans[r]|site;old=choice[r];new=maxset(r,child)
            childbound=bound+new.bit_count()-old.bit_count()
            children.append((childbound,r,child,new))
        upper=best
        for childbound,r,ban,new in sorted(children,reverse=True):
            if childbound<=best:continue
            oldb,oldc=bans[r],choice[r];bans[r],choice[r]=ban,new
            upper=max(upper,rec(bans,choice,childbound))
            bans[r],choice[r]=oldb,oldc
        return max(best,min(upper,bound-loss))
    choice=[maxset(r,0) for r in range(len(ordered))];root=len(fixed)+sum(m.bit_count() for m in choice)
    ub=rec([0]*len(ordered),choice,root)
    return dict(axes=axes,root=root,nodes=nodes,lb=best,ub=ub,
                add=sorted(map(list,record-original)),drop=sorted(map(list,original-record)))

def main():
    ap=argparse.ArgumentParser();ap.add_argument("--key",default="0-0");ap.add_argument("--rank",type=int,default=3)
    ap.add_argument("--nodes",type=int,default=200);ap.add_argument("--record",action="store_true");args=ap.parse_args()
    t=time.process_time();c=json.loads((HERE/"search.json").read_bytes())["checked"]["best"][args.key]
    a,b=decode(c["left"]),decode(c["right"]);original=compose(a,b,packing(a&b,7)[0])
    results=[board(original,list(axes),args.nodes) for axes in combinations(range(8),args.rank)]
    bounds=Counter((r["lb"],r["ub"]) for r in results)
    data=dict(key=args.key,rank=args.rank,limit=args.nodes,rows=results)
    file=HERE/f"cols-{args.key}-{args.rank}.json"
    if args.record:file.write_text(json.dumps(dict(checked=data,cpu_seconds=round(time.process_time()-t,4)),indent=1)+"\n")
    else:assert data==json.loads(file.read_bytes())["checked"]
    print(args.key,args.rank,args.nodes,sorted(bounds.items()),"nodes",sum(r["nodes"] for r in results),"cpu",round(time.process_time()-t,3))
if __name__=="__main__":main()

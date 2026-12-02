"""Opposite Q4 corners of a transverse square, with two cheap Q5 paths between them."""
from collections import Counter,defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import resource
import time
from audit import CAP,HERE,SOURCE,edges,geom,join,mapper,no_squares,orbit,solve,source5


def four_scores():
    z=json.loads((SOURCE/"cheap.json").read_bytes())["rows"]
    assert z==sorted(z) and z[-1][0]//(1<<40)>=CAP
    physical=sorted(edges(4),key=lambda e:((0,0,0,e[0]) if e[1]-e[0]==1
                                           else (1,1-(e[0]&1),e[1]-e[0],e[0])))
    trans=mapper([edges(4).index(e) for e in physical])
    fees={}
    for raw,mask in z:
        fee=raw//(1<<40)
        if fee>=CAP:break
        w=trans(mask)
        if w in fees:
            assert fees[w]==fee;continue
        for x in orbit(4,w):fees[x]=fee
    return fees


def q4restrictions():
    E=edges(6);ix={e:k for k,e in enumerate(edges(4))}
    result=[]
    for i,j in combinations(range(6),2):
        axes=[k for k in range(6) if k not in (i,j)]
        rem={v:sum(((v>>k)&1)<<t for t,k in enumerate(axes)) for v in range(64)}
        for a,b in [(0,0),(1,0),(0,1),(1,1)]:
            fixed=(a<<i)|(b<<j);mask=(1<<i)|(1<<j)
            lut=mapper([ix[rem[x],rem[y]] if x&mask==fixed and y&mask==fixed else None for x,y in E])
            result.append((i,j,lut))
    return result


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--out",type=Path);args=parser.parse_args()
    cpu=time.process_time();wall=time.perf_counter();fees=four_scores()
    q4=q4restrictions();interior=[f for i,j,f in q4 if j<4]
    assert len(interior)==24 and len(q4)==60
    def price(z):return 2*sum(fees.get(f(z),CAP) for _,_,f in q4)
    # A directed arc between two ordered Q4s is a cheap Q5 with specified
    # crossing edges. No Q6 catalogue enters the construction.
    five={};arcs=defaultdict(list);sub=geom(5)[1]
    for s,w in source5():
        if w in five:assert five[w]==s;continue
        for v in orbit(5,w):five[v]=s
    for w,s in five.items():
        a,b=sub[-2](w),sub[-1](w);arcs[a].append((b,w,s))
    corner={};unused=set(arcs)
    while unused:
        x=next(iter(unused));o=orbit(4,x);k=min(o)
        corner.update(dict.fromkeys(o,k));unused-=o
    assert all(k in arcs for k in corner.values())
    twostep=pairs=illegal=direct=0;hits={};bound=5*CAP//2
    for a in sorted(set(corner.values())):
        assert a in fees
        diagonal=defaultdict(list)
        # Normalize the corner of smallest isometry code to a.
        for b,ab,pab in arcs[a]:
            if corner[b]<a:continue
            for c,bc,pbc in arcs[b]:
                if corner[c]<a:continue
                diagonal[c].append((b,ab,bc,pab+pbc));twostep+=1
        for c,paths in diagonal.items():
            for i,(b,ab,bc,p) in enumerate(paths):
                for h in range(i+1):
                    d,ad,dc,q=paths[h];pairs+=1
                    # The last 16 bits are the joins of the Q5 arc. This is
                    # the only possible family of unexamined four-cycles.
                    if (ab&bc&ad&dc)>>64:
                        illegal+=1;continue
                    known=p+q-fees[a]-fees[b]-fees[c]-fees[d]
                    assert known>=0
                    if known>=bound:continue
                    w=join(6,ab,dc,(ad>>64)|((bc>>64)<<16))
                    half=known
                    for f in interior:
                        half+=fees.get(f(w),CAP)
                        if half>=bound:break
                    if half<bound:
                        assert no_squares(6,w) and price(w)==2*half
                        assert hits.setdefault(w,2*half)==2*half
                    direct+=1
    def classes(entries):
        cost=dict(entries);left=set(cost);result=[]
        while left:
            v=next(iter(left));o=orbit(6,v);rep=min(o);s=cost[v]
            assert all(cost[q]==s for q in left&o)
            result.append((s,rep,len(o)));left-=o
        return sorted(result)
    ours=classes(hits.items())
    archive=json.loads((SOURCE/"six-x5.json").read_bytes())["checked"]
    assert archive["cutoff"]==5*CAP and archive["q4_cap"]==CAP
    rows=archive["representatives"]
    for s,w in rows:assert no_squares(6,w) and price(w)==s
    assert ours==classes((w,s) for s,w in rows)
    stamp=time.process_time()
    # The solver's native threshold is CAP. Dividing the integer score by
    # five exactly implements the new strict 5*CAP threshold without rounding.
    next_level,q7=solve(6,[(Fraction(s,5),w) for s,w,_ in ours])
    assert not next_level and not q7["all_2n_face_domains_nonempty"]
    q7_cpu=time.process_time()-stamp
    info=dict(four_cheap_labels=len(fees),five_cheap_labels=len(five),q4_corner_labels=len(arcs),
              q4_corner_classes=len(set(corner.values())),two_step_paths=twostep,unordered_path_pairs=pairs,
              new_full_square=illegal,scored_path_pairs=direct,normalized_hits=len(hits),canonical=ours,
              normalized_score_multiplicities=sorted(Counter(hits.values()).items()),
              archived_rows_rescored=len(rows),archived_score_multiplicities=sorted(Counter(s for s,w in rows).items()),
              threshold_strict=5*CAP,raw_C4_scale=1<<40,
              q7=q7,q7_cpu=q7_cpu,
              input_sha256={p:sha256((SOURCE/p).read_bytes()).hexdigest() for p in ("cheap.json","five.json")},
              cpu_seconds=time.process_time()-cpu,wall_seconds=time.perf_counter()-wall,
              max_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if args.out:args.out.write_text(json.dumps(info,indent=1)+"\n")
    print(info)


if __name__=="__main__":main()

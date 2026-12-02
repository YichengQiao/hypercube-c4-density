"""Classify a wider inclusive six-cube price window from the pinned five-cube catalogue."""
import argparse
from collections import Counter, defaultdict
import inspect
import json
from pathlib import Path
import resource
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
J = HERE.parents[1]
sys.path.insert(0, str(J/"phase18/geometry"))
import six
import seven_cut as geom
C = 80000000000000
LIMIT = 583326475086958

def change(src, old, new):
    assert src.count(old) == 1, old
    return src.replace(old, new)

def two():
    fn = six.missing.compute
    src = change(inspect.getsource(fn), "k=multiplier-1", "k=n-2")
    src = change(src, "limit=multiplier*cut", f"limit={LIMIT+1}")
    scope = dict(fn.__globals__)
    exec(compile(src, "all-opposite-pairs", "exec"), scope)
    out = scope["compute"](7,6)
    assert out["cutoff"] == LIMIT+1
    rows = out.pop("representatives")
    return dict(stats=out,rows=rows)

def one():
    # Reuse the exact horizontal and vertical edge tables; replace the old
    # integer-multiple cutoff and allow any three, four or five lateral axes.
    origin = six.HERE
    src = (origin/"onepair.cpp").read_text()
    for old,new in [
        ("U ceiling=(mult-5)*C;", f"U ceiling={LIMIT}ULL-5*C;"),
        ("<11-mult", "<3"),
        ("if(singles<3)", "if(singles<3)"),
        ("2*half>U(mult)*C", f"2*half>{LIMIT}ULL"),
        ("for(int omitted=-1;omitted<(mult==6?0:5);++omitted){",
         "for(unsigned chosen=0;chosen<32;++chosen){if(popcount(chosen)<3)continue;"),
        ("if(j!=omitted)", "if(chosen&(1U<<j))"),
        ("U limit=(mult-(10-d))*C;", f"U limit={LIMIT}ULL-(10-d)*C;")]:
        if old=="<11-mult":
            assert src.count(old)==2
            src=src.replace(old,new)
        elif old!=new:
            src=change(src,old,new)
    with TemporaryDirectory() as tmp:
        six.HERE=Path(tmp)
        try:
            (six.HERE/"onepair.cpp").write_text(src)
            return six.one(7)
        finally:
            six.HERE=origin

def zero():
    # With no opposite low pair at least five distinct axes contain a low side.
    cap,roots,fees=six.catalogue()
    assert cap==C and 7*C < LIMIT < 8*C
    four=six.four_scores()
    g=geom.shadows(6)
    f=geom.shadows(5)
    loc=defaultdict(list)
    for word,fee in fees.items():
        loc[geom.move(word,f[8][1])].append((word,fee))
    squares=[]
    idx={e:i for i,e in enumerate(geom.edges(6))}
    for i,j in geom.combinations(range(6),2):
        for x in range(64):
            if x & ((1<<i)|(1<<j)): continue
            a,b=x^(1<<i),x^(1<<j)
            y=a^(1<<j)
            squares.append(sum(1<<idx[e] for e in ((x,a),(x,b),(a,y),(b,y))))
    regions=six.q4restrictions()
    hit={}
    counts=Counter()
    for low_count in (5,6):
        budget=LIMIT-(12-low_count)*C
        for root in sorted(roots):
            price=fees[root]
            if low_count*price>budget: continue
            # Root is the least-price low facet. Its free-axis order was normalized
            # when the given representative was chosen, hence all omitted axes.
            options=[]
            for j in range(5):
                choices=[]
                for k in (2*j,2*j+1):
                    for u,s in loc[geom.move(root,f[k][1])]:
                        if price<=s and s+(low_count-1)*price<=budget:
                            choices.append((k,geom.move(u,g[k][0]),s))
                options.append(choices)
            for indices in geom.combinations(range(5),low_count-1):
                pool=sorted([options[j] for j in indices],key=len)
                if any(not x for x in pool):continue
                suffix=[0]*(len(pool)+1)
                for j in reversed(range(len(pool))):suffix[j]=suffix[j+1]+min(s for k,u,s in pool[j])
                def visit(depth,mask,word,total):
                    if total+suffix[depth]>budget:return
                    counts["branches"]+=1
                    if depth<len(pool):
                        for k,u,s in pool[depth]:
                            if not (word^u)&mask&g[k][2]:
                                visit(depth+1,mask|g[k][2],word|u,total+s)
                        return
                    if any(word&q==q for q in squares):return
                    free=((1<<192)-1)^mask
                    assert free.bit_count()==(11 if low_count==5 else 6)
                    # Score all four-faces already fixed, then tabulate only
                    # completions on the free bits of other four-faces.
                    tables=[]
                    total4=0
                    for _,_,extract in regions:
                        local=extract(word)
                        rem=extract(free)
                        if not rem:
                            total4+=four.get(local,C)
                        else:
                            tables.append((extract,local))
                    if 2*total4>LIMIT:return
                    q=free
                    while True:
                        w=word|q
                        if not any(w&t==t for t in squares):
                            value=total4
                            for extract,local in tables:
                                value+=four.get(local|extract(q),C)
                                if 2*value>LIMIT:break
                            if 2*value<=LIMIT:
                                st=[geom.move(w,t) in fees for _,t,_ in g]
                                if sum(st)==low_count and not any(st[a] and st[a+1] for a in range(0,12,2)):
                                    assert hit.setdefault(w,2*value)==2*value
                        if not q:break
                        q=(q-1)&free
                visit(0,g[10][2],geom.move(root,g[10][0]),price)
    return dict(stats=dict(counts),rows=sorted((s,w) for w,s in hit.items()))

def main():
    p=argparse.ArgumentParser()
    p.add_argument("case",choices=("zero","one","two"))
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    start=time.monotonic()
    data=json.loads(json.dumps(dict(zero=zero,one=one,two=two)[args.case]()))
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu_s=round(time.process_time()+usage.ru_utime+usage.ru_stime,3),
              wall_s=round(time.monotonic()-start,3),peak_kib=max(usage.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    path=HERE/(args.case+".json")
    if args.record:path.write_text(json.dumps(dict(checked=data,cost=cost),indent=1)+"\n")
    else:assert data==json.loads(path.read_bytes())["checked"]
    print(args.case,len(data["rows"]), sorted(set(r[0] for r in data["rows"])),cost,flush=True)

if __name__=="__main__":main()

"""Allow expensive five-facets when reconstructing a six-cube from two opposite pairs."""
import argparse
from collections import defaultdict
from functools import cache
from pathlib import Path
import json,time,sys
from glue import HERE,source,orbit,maps,edges,project,remove,transform_map,mapped,join,bits,translate_tables,read


def compute(multiplier,n):
    d=n-1
    if n==6:
        raw,cut=source(d)
    else:
        src=read(HERE/f"level{d}.json")["checked"] if d>6 else read(HERE/"six-x5.json")["checked"]
        raw,cut=src["representatives"],src["cutoff"]
    k=multiplier-1
    assert 0<=k<=n-2
    limit=multiplier*cut
    subs,bridges,*_=maps(d)
    byword={};reps=[]
    for s,w in sorted(raw):
        if w in byword:
            assert byword[w]==s
            continue
        words=orbit(d,w)
        assert byword.keys().isdisjoint(words)
        byword.update(dict.fromkeys(words,s))
        reps.append((s,min(words)))
    four={}
    if n==6:
        for s,w in source(4)[0]:
            if s>=cut:break
            four.update(dict.fromkeys(orbit(4,w),s))
    one=defaultdict(list);both=defaultdict(list)
    for w,s in byword.items():
        l,r,conn=project(w,subs[-2]),project(w,subs[-1]),project(w,bridges)
        one[l].append((r,conn,s));both[l,r].append((w,s))
    @cache
    def match(j,l,r):
        order=[i for i in range(d) if i!=j]+[j]
        mapping=transform_map(d,lambda v:sum(((v>>i)&1)<<p for i,p in enumerate(order)))
        return [(mapped(w,mapping),s) for w,s in both[l,r]]
    vt=[translate_tables([remove(v,j//2) if (v>>(j//2))&1==j%2 else -1 for v in range(1<<d)]) for j in range(2*d)]
    @cache
    def up(w,j,b):
        lo=(1<<j)-1
        return sum(1<<((v&lo)|((v&~lo)<<1)|(b<<j)) for v in bits(w))
    @cache
    def cost(a,b,c):
        w=join(d,a,b,c)
        if w in byword:return byword[w]
        if n>6:return cut
        s=sum(four.get(project(w,t),cut) for t in subs)
        assert s>=cut
        return s
    pts=set();solutions={}
    anchors=0;sidepairs=0;trials=0
    for s,a in reps:
        # At least 6-k axes have both facets cheap. Choose a cheapest facet
        # among these clean axes, without imposing minimality on the bad axes.
        if 2*(n-k)*s>=limit:continue
        anchors+=1
        lows=[project(a,t) for t in subs]
        axes=sorted(range(d),key=lambda j:len(one[lows[2*j]])*len(one[lows[2*j+1]]))
        for j in axes[:k+1]:
            for x,wx,sx in one[lows[2*j]]:
                if sx<s:continue
                for y,wy,sy in one[lows[2*j+1]]:
                    if sy<s:continue
                    if s+sx+sy>=limit:continue
                    sidepairs+=1
                    for b,sb in match(j,x,y):
                        if sb<s:continue
                        price=s+sb+sx+sy
                        if price>=limit:continue
                        trials+=1
                        c=up(wx,j,0)|up(wy,j,1)
                        item=(a,b,c)
                        if item in pts:continue
                        pts.add(item)
                        for h in range(2*d):
                            if h//2!=j:
                                price+=cost(lows[h],project(b,subs[h]),project(c,vt[h]))
                                if price>=limit:break
                        if price<limit:
                            w=join(n,a,b,c)
                            assert solutions.setdefault(w,price)==price
    return dict(dimension=n,cutoff=limit,**({"q4_cap":cut} if n==6 else {"input_cap":cut}),multiplier=multiplier,anchors=anchors,
                side_pairs=sidepairs,top_trials=trials,distinct_trials=len(pts),
                representatives=sorted((s,w) for w,s in solutions.items()))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--multiplier",type=int,default=3)
    p.add_argument("--dim",type=int,default=6)
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    dest=HERE/(f"six-x{a.multiplier}.json" if a.dim==6 else f"level{a.dim}.json")
    start=time.process_time();wall=time.perf_counter()
    z=json.loads(json.dumps(compute(a.multiplier,a.dim)))
    r=dict(checked=z,cpu_s=time.process_time()-start,wall_s=time.perf_counter()-wall)
    if a.save:dest.write_text(json.dumps(r,indent=2)+"\n")
    else:assert z==read(dest)["checked"]
    print({k:v for k,v in z.items() if k!="representatives"},len(z["representatives"]),r["cpu_s"])

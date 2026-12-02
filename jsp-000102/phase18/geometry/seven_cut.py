"""Extend the complete six-cube catalogue to the inclusive seven-times-C threshold."""
from collections import defaultdict,Counter
from functools import cache
from pathlib import Path
from itertools import combinations
from resource import RUSAGE_CHILDREN,getrusage
import json,sys,time
from six import HERE,JSP,catalogue,one,two,four_scores,q4restrictions,no_squares,orbit,maps,project
sys.path.insert(0,str(JSP/"phase16/seven"))
from verify import shadows,move,edges

def zero():
    C,roots,fees=catalogue();four=four_scores()
    g=shadows(6);f=shadows(5)
    traces=defaultdict(list)
    for w,s in fees.items():traces[move(w,f[8][1])].append((w,s))
    full=(1<<192)-1
    all_squares=[];phy={e:i for i,e in enumerate(edges(6))}
    for i,j in combinations(range(6),2):
        for x in range(64):
            if x&(1<<i|1<<j):continue
            a=x|1<<i;b=x|1<<j;y=a|b
            all_squares.append(sum(1<<phy[e] for e in ((x,a),(x,b),(a,y),(b,y))))
    regions=q4restrictions();solutions={};stat=Counter()
    for r in sorted(roots):
        prev=fees[r]
        if 6*prev>C:continue
        domain=[]
        for j in range(5):
            opts=[]
            for k in (2*j,2*j+1):
                for v,c in traces[move(r,f[k][1])]:
                    if prev<=c and c+5*prev<=C:opts.append((k,move(v,g[k][0]),c))
            domain.append(opts)
        if any(not o for o in domain):continue
        domain.sort(key=len);suffix=[0]*6
        for j in reversed(range(5)):suffix[j]=suffix[j+1]+min(c for k,w,c in domain[j])
        if prev+suffix[0]>C:continue
        stat["roots"]+=1
        def visit(offs,used,word,cost,pins):
            if cost+suffix[offs]>C:return
            stat["nodes"]+=1
            if offs==5:
                if any(word&q==q for q in all_squares):return
                stat["partial"]+=1
                free=full^used;assert free.bit_count()==6
                opts=free
                while True:
                    complete=word|opts
                    if not any(complete&t==t for t in all_squares):
                        st=[move(complete,t) in fees for _,t,_ in g]
                        if all(st[j]+st[j+1]==1 for j in range(0,12,2)):
                            stat["one_per_axis"]+=1
                            value=2*sum(four.get(fn(complete),C) for _,_,fn in regions)
                            if value<=7*C:
                                assert solutions.setdefault(complete,value)==value
                    if opts==0:break
                    opts=(opts-1)&free
                return
            for k,v,c in domain[offs]:
                if not (word^v)&used&g[k][2]:
                    visit(offs+1,used|g[k][2],word|v,cost+c,pins+[k])
        visit(0,g[10][2],move(r,g[10][0]),prev,[10])
    return dict(stats=dict(stat),rows=sorted([s,w] for w,s in solutions.items()))

def summary():
    C,roots,fees=catalogue();four=four_scores();q4=q4restrictions();sub=maps(6)[0]
    seen={};res=[]
    for mode,minpairs in [("zero",0),("one",1),("two",2)]:
        rows=json.loads((HERE/(mode+"-7c.json")).read_bytes())["checked"]["rows"]
        for s,w in rows:
            assert no_squares(6,w)
            assert s==2*sum(four.get(f(w),C) for _,_,f in q4)<=7*C
            low=[project(w,f) in fees for f in sub]
            p=sum(low[i] and low[i+1] for i in range(0,12,2))
            assert sum(low)>=6 and min(2,p)==minpairs
            if w in seen:assert seen[w]==s;continue
            o=orbit(6,w);assert seen.keys().isdisjoint(o);seen.update(dict.fromkeys(o,s))
            res.append([s,min(o),len(o),w.bit_count(),p])
    previous=json.loads((HERE/"summary.json").read_bytes())["checked"]["classes"]
    assert sorted(r for r in res if r[0]<=6*C)==previous
    return dict(inclusive=7*C,orbits=len(res),labels=len(seen),classes=sorted(res),
                next_nonold_price=min((r[0] for r in res if r[0]>6*C),default=7*C+2))

if __name__=="__main__":
    which=sys.argv[1];clock=time.process_time();t=time.perf_counter()
    fun={"zero":zero,"one":lambda:one(7),"two":lambda:two(7),"summary":summary}
    data=json.loads(json.dumps(fun[which]()))
    child=getrusage(RUSAGE_CHILDREN)
    result=dict(checked=data,cpu_s=time.process_time()-clock+child.ru_utime+child.ru_stime,wall_s=time.perf_counter()-t)
    f=HERE/(which+"-7c.json")
    if "--save" in sys.argv:f.write_text(json.dumps(result,indent=1)+"\n")
    else:assert data==json.loads(f.read_bytes())["checked"]
    print(which,{k:v for k,v in data.items() if k not in ("rows","classes")},len(data.get("rows",data.get("classes",[]))),result["cpu_s"])

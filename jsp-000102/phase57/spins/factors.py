"""Max-sum bucket elimination on the high-level row 401 relaxation."""
from collections import defaultdict
from itertools import combinations
import json,time
import physical as p

T=set(p.readrow(401));F=p.faces
def factors(conf):
    factors=[]
    def add(kind,obj,scope,value):
        scope=tuple(sorted(set(scope)))
        table=[]
        for word in range(1<<len(scope)):
            selected={e for j,e in enumerate(scope) if word>>j&1}
            table.append(value(selected))
        factors.append((scope,table,kind,obj))
    for e in sorted(T):add('role',e,[e],lambda g,e=e: 0 if e in g else -3)
    for i,f in enumerate(F):
        S=set(f)
        if len(S&T)>=2:
            add('full',i,S-T,lambda g,S=S:int(S<=g|T))
        if i in conf['ou']:
            a,b,c,d=f
            add('opposite',i,S-T,lambda g: -int((S&(g|T)) in ({a,d},{b,c})))
        if i in conf['no_full']:add('c4',i,f,lambda g,S=S:-27*int(S<=g))
        if i in conf['parity']:
            odd=1-(len(S&T)%2)
            add('parity',i,f,lambda g,odd=odd: -27*int(len(g)%2!=odd))
    for v in conf['qu']:
        S=set(p.star(v))
        def price(g):
            d=len(S & (T|g))
            return -({7:1,8:3}.get(d,0))
        add('high_degree',v,S-T,price)
    return factors

def project(scope,sub):
    return [sum(((w>>scope.index(e))&1)<<i for i,e in enumerate(sub)) for w in range(1<<len(scope))]
def optimize(data,capture=False):
    st=time.process_time();graph=defaultdict(set)
    for S,*_ in data:
        for e in S:graph[e].update(set(S)-{e})
    active=[(s,h,i) for i,(s,h,_,_) in enumerate(data)]
    log=[];states=0;steps=[]
    while graph:
        x=min(graph,key=lambda e:(sum(v not in graph[u] for u,v in combinations(graph[e],2)),len(graph[e]),e))
        scope=tuple(sorted(graph[x])); n=len(scope);whole=(x,)+scope
        terms=[(s,h,i) for s,h,i in active if x in s]
        active=[(s,h,i) for s,h,i in active if x not in s]
        total=[0]*(1<<(n+1));states+=len(total)
        for s,h,i in terms:
            ix=project(whole,s)
            total=[v+h[a] for v,a in zip(total,ix)]
        h=[max(total[2*m],total[2*m+1]) for m in range(1<<n)]
        uid=len(data)+len(log)
        active.append((scope,h,uid));log.append((x,n,min(h),max(h)))
        if capture: steps.append((whole,[i for _,_,i in terms],scope,h,uid))
        for u in scope:graph[u].update(set(scope)-{u});graph[u].discard(x)
        del graph[x]
    if capture:return steps,[i for _,_,i in active]
    return {'optimum':sum(tab[0] for _,tab,i in active),'elimination':log,'states':states,
            'width':max(row[1] for row in log),'cpu_s':time.process_time()-st}

if __name__=='__main__':
    import sys
    conf=json.loads((p.HERE/'small.json').read_bytes())['settings']
    ds=factors(conf);r=optimize(ds);print(r['optimum'],len(ds),len(r['elimination']),r['width'],r['states'],r['cpu_s'],flush=True)
    assert r['optimum']==0
    dst=p.HERE/'factor-result.json'
    if '--record' in sys.argv:dst.write_text(json.dumps(r,indent=1)+'\n')
    old=json.loads(dst.read_bytes())
    assert {k:v for k,v in old.items() if k!='cpu_s'}==json.loads(json.dumps({k:v for k,v in r.items() if k!='cpu_s'}))

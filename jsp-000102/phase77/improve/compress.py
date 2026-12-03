"""Enumerate the relevant small downsets including their actual directions."""
import json,time
if not __debug__:raise ValueError('no -O')
start=time.process_time()
axes=[1<<i for i in range(6)]
parent=[sum(1<<(x^a) for a in axes if x&a) for x in range(64)]
ans={}
def walk(x,M,n,F):
    b=40-2*n
    if 12<=b<=20:
        lower=b+sum(max(b,44-2*b,42-b-2*f) for f in F)
        d=ans.setdefault(b,dict(count=0,min=1000))
        d['count']+=1
        if lower<d['min']:d.update(min=lower,F=F,witness=hex(M))
    if n==14:return
    for y in range(x,64):
        if parent[y]&M!=parent[y]:continue
        walk(y+1,M|(1<<y),n+1,[f+bool(y&a) for a,f in zip(axes,F)])
walk(0,0,0,[0]*6)
print(json.dumps(dict(bounds=ans,minimum=min(d['min'] for d in ans.values()),
                      cpu_seconds=time.process_time()-start),indent=2))

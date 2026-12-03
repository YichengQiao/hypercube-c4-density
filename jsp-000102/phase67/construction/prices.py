"""Integer weak dual checks. SciPy is used only by the optional --generate route."""
from itertools import combinations
import gzip
import json
from pathlib import Path
import sys
import time
from verify import check,packing,decode,compose
HERE=Path(__file__).resolve().parent
CAP=[0,1,3,9,24,56,132,304]

def geometry():
    edges=[(x,x+(1<<i)) for i in range(8) for x in range(256) if not(x>>i&1)]
    faces=[]
    for m in range(256):
        k=m.bit_count()
        if not 2<=k<=7:continue
        for z in range(256):
            if z&m:continue
            vs=[e for e,(x,y) in enumerate(edges) if x&~m==y&~m==z]
            faces.append((k,vs))
    return edges,faces

def checked(origin,axes,edges,faces,weights,keep=False):
    fixed=sum((y-x).bit_length()-1 not in axes for x,y in origin);scale=1000000
    load=[0]*1024;cost=scale*fixed;used=set()
    for r,price in weights:
        assert 0<=r<len(faces) and price>0
        k,es=faces[r];used.add(k);cost+=price*CAP[k]
        for i in es:load[i]+=price
    for i,e in enumerate(edges):
        if i//128 in axes or (keep and e not in origin):cost+=max(0,scale-load[i])
        elif e in origin:cost-=load[i]
    return [cost,sorted(used)]

def generate(origin,edges,faces,keep=False):
    sys.path.insert(0,str(HERE.parents[1]/"phase9/upper/.deps"))
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.optimize import linprog, OptimizeWarning
    import warnings
    warnings.simplefilter("ignore",OptimizeWarning)
    use=[r for r,(k,ids) in enumerate(faces) if not keep or sum(edges[i] in origin for i in ids)==CAP[k]]
    idx=[(i,j) for i,r in enumerate(use) for j in faces[r][1]]
    rows,cols=zip(*idx)
    A=coo_matrix((np.ones(len(idx)),(rows,cols)),shape=(len(use),1024)).tocsr()
    b=np.array([CAP[faces[r][0]] for r in use]);objective=-np.ones(1024);results=[]
    start=time.process_time()
    fname=HERE/"keep-prices.json.gz"
    if keep and fname.exists():results=json.loads(gzip.decompress(fname.read_bytes()))
    for c in combinations(range(8),2):
        axes=[i for i in range(8) if i not in c]
        if any(tuple(r['closed'])==c for r in results):continue
        if keep and time.process_time()-start>=19:break
        bounds=[(0,1) if i//128 in axes or (keep and e not in origin) else (int(e in origin),)*2 for i,e in enumerate(edges)]
        s=linprog(objective,A_ub=A,b_ub=b,bounds=bounds,method="highs-ds",options=dict(threads=1,time_limit=3.0))
        assert s.success
        w=[[use[i],int(round(-u*1000000))] for i,u in enumerate(s.ineqlin.marginals) if -u*1000000>=0.5]
        val,k=checked(origin,axes,edges,faces,w,keep)
        results.append(dict(closed=c,price=w,numerator=val,dimensions=k))
    return results

def main():
    start=time.process_time()
    c=json.loads((HERE/"search.json").read_bytes())["checked"]["best"]["0-0"]
    a,b=decode(c["left"]),decode(c["right"]);origin=compose(a,b,packing(a&b,7)[0])
    assert len(origin)==682 and check(origin,8)["squares"][-1]==0
    keep="--keep" in sys.argv
    es,fs=geometry();fn=HERE/("keep-prices.json.gz" if keep else "six-prices.json.gz")
    if "--generate" in sys.argv:
        data=generate(origin,es,fs,keep)
        fn.write_bytes(gzip.compress(json.dumps(data,separators=(",",":")).encode(),mtime=0))
    data=json.loads(gzip.decompress(fn.read_bytes()))
    pairs=list(map(list,combinations(range(8),2)))
    assert [r["closed"] for r in data]==(pairs[:len(data)] if keep else pairs)
    for r in data:
        axes=[i for i in range(8) if i not in r["closed"]]
        assert checked(origin,axes,es,fs,r["price"],keep)==[r["numerator"],r["dimensions"]]
        assert 682000000<=r["numerator"]
    print("bounds",min(r["numerator"] for r in data),max(r["numerator"] for r in data),
          "below 683",sum(r["numerator"]<683000000 for r in data),"cpu",round(time.process_time()-start,3))
if __name__=="__main__":main()

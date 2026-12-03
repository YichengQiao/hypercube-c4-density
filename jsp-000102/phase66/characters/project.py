"""Max-plus price of the 40 heavy holes on either side of any Walsh character."""
from itertools import product
from functools import lru_cache
from pathlib import Path
import json,sys,time
import numpy as np
D=Path(__file__).resolve().parent
J=D.parents[1]
H=40
def table():
    words=list(map(int,(J/'phase63/transfer/caps.txt').read_bytes().split()))
    caps={}
    for d in range(1,5):
        n=1<<(1<<d);caps[d]=words[:n];words=words[n:]
    assert not words
    return caps
def project(caps):
    @lru_cache(None)
    def cells(d,t,sign):
        marked=sum(1<<x for x in range(1<<d) if ((x&((1<<t)-1)).bit_count()%2)^sign)
        best={}
        for w,z in enumerate(caps[d]):
            a=(marked&w).bit_count();b=w.bit_count()-a
            best[a,b]=max(best.get((a,b),-1),z)
        return best
    @lru_cache(None)
    def bound(d,t,swap):
        block=1<<(7-d)
        dp=np.full((H+1,H+1),-10000,dtype=np.int32);dp[0,0]=0
        for i in range(block):
            new=np.full_like(dp,-10000)
            for (a,b),z in cells(d,t,int(swap and i>=block//2)).items():
                v=new[a:,b:]
                np.maximum(v,dp[:H+1-a,:H+1-b]+z,out=v)
            dp=new
        return [int(dp[a,H-a]) for a in range(H+1)]
    rows=[];stats=[]
    for k in range(1,8):
        allowed=set(range(41))
        for d in range(1,5):
            for t in range(max(0,k+d-7),min(k,d)+1):
                vals=bound(d,t,k>t)
                assert vals==vals[::-1]
                allowed&={a for a,v in enumerate(vals) if v>=85*d}
                rows.append([k,d,t,vals])
        stats.append(sorted(allowed))
    return rows,stats
def main(record):
    start=time.process_time();rows,stats=project(table())
    data={'rows':rows,'ranges':stats}
    dest=D/'projection.json'
    if record:dest.write_text(json.dumps(dict(checked=data,cpu_s=round(time.process_time()-start,3)),separators=(',',':'))+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==data
    print([(j+1,min(a),max(a)) for j,a in enumerate(stats)],flush=True)
if __name__=='__main__':main('--record' in sys.argv)

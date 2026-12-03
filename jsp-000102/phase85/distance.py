from pathlib import Path
import sys,inspect,collections
sys.path.insert(0,str(Path(__file__).resolve().parent/'q5'))
from neighbors import *
s=inspect.getsource(blades).split('          for l,F')[0]+"""          yield o,g
"""
exec(s)
S=graph();ex=(51,52,69,70)

def work():
    import time
    st=time.process_time()
    quotas=[len(x.split())-1 for x in gzip.open(D/'remaining.txt.gz')]
    assert len(quotas)==77 and sum(quotas)==756279
    dist=[[448]*77 for _ in S]
    for i,a in blades(tuple(range(77))):
        r=dist[i]
        for j,b in enumerate(S):r[j]=min(r[j],(a&~b).bit_count())
    assert all(dist[i][j]==dist[j][i] and (dist[i][j]==0)==(i==j)for i in range(77)for j in range(77))
    seen=set(ex);out=[]
    for i,r in enumerate(dist):
        if i in seen:continue
        q=[i];seen.add(i)
        for k in q:
            for j,n in enumerate(dist[k]):
                if n==1 and j not in seen:seen.add(j);q.append(j)
        out.append(dict(component=sorted(q),counts=[quotas[k]for k in sorted(q)],closed=min(dist[u][k]for k in q for u in ex)))
    out.sort(key=lambda x:min(x['counts']))
    print(len(out),out[:4])
    data=dict(checked=dict(components=out,distance=dist),cpu=time.process_time()-st)
    f=D.parent/'components.json.gz'
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(data).encode(),mtime=0))
    else:assert json.load(gzip.open(f))['checked']==data['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    work()

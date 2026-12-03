"""Field test on the 17-edit, v=3, z=0 survivors after coarse pricing."""
from tighten import *
def read(key):return json.loads(gzip.decompress((P/(key+'.gz')).read_bytes()))['checked']
def go(t,start,n):
    s=cpu()
    w=read('flat')['words']; ids=[j for i in range(0,len(w),500)for j in read(f'fast-{i}')['ids']]
    ids=ids[start:start+n]
    q=run([t/'mark'],''.join(' '.join(map(str,w[i]))+'\n'for i in ids).encode())
    assert len(ids)==int(q.stderr.split()[0])
    labels=int(q.stderr.split()[1])
    m=q.stdout
    stages=[]
    for k in (0,12,18):
        info,m=step(t,k,m)
        print(start,k,len(ids),labels,info[-2:],cpu()-s,flush=True)
        stages.append(info)
    tail=[[ids[int(r.split()[0])],*map(int,r.split()[19:])]for r in m.splitlines()]
    return dict(checked=dict(ids=ids,labels=labels,digest=sha(q.stdout),stages=stages,tail=tail),cpu=cpu()-s)
def all(t):
    n=sum(len(read(f'fast-{i}')['ids'])for i in range(0,len(read('flat')['words']),500))
    for i in range(0,n,100):record(P/f'field-{i}.gz',go(t,i,100))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);build(t);all(t)


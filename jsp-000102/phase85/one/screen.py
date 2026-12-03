from geo import *
import tighten
def build(t):
    tighten.build(t)
    p=t/'field.cpp';s=p.read_text()
    assert 'defects==55' in s and 'loss[17]'in s
    p.write_text(s.replace('defects==55','defects==57'))
    cc(p,t/'field')
def rb(name):return json.loads(gzip.decompress((P/(name+'.gz')).read_bytes()))['checked']
def trial(t,w,start):
    st=cpu()
    p=run([t/'mark'],''.join(' '.join(map(str,z))+'\n'for z in w).encode())
    N,K=map(int,p.stderr.split())
    assert N==len(w)
    steps=[];code=p.stdout
    for depth in (0,12,24):
        m,code=tighten.step(t,depth,code)
        steps.append(m)
    rows=[]
    for r in code.splitlines():
        i,k,*v=map(int,r.split())
        assert len(v)==k+17 and v[:17]==w[i] and k
        rows.append([start+i,*v[17:]])
    print('block',start,N,K,len(rows),sum(len(r)-1 for r in rows),cpu()-st,flush=True)
    return dict(start=start,n=N,masks=K,digest=sha(p.stdout),steps=steps,rows=rows)
if __name__=='__main__':
    if not __debug__:raise ValueError
    st=cpu()
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);build(t)
        w=rb('words')['words']
        rows=[trial(t,w[i:i+50],i)for i in range(0,len(w),50)]
        record(P/'screen.gz',dict(checked=rows,cpu=cpu()-st))

"""Deterministic stratified sample and comparison with the scalar worker."""
from fast import *
import os,gzip,json,subprocess as sp
def prepare(f,n):
    b=gzip.decompress(f.read_bytes())
    data=json.loads((D.parent/'open17/5.json').read_bytes())['checked']
    assert geo.sha(b)==data['sha']
    w=json.loads(b)['words'];ids=[i for i,(v,x)in enumerate(w)if len(x)==17]
    n=min(n,len(ids)); take=[ids[i*len(ids)//n]for i in range(n)]
    return len(w),len(ids),[[i,w[i][1]]for i in take]
def test(t,exe,rows,cfg):
    st=geo.cpu();cap,width,style,tweak=cfg
    assert 'CUBE48_EMIT_PLAN' not in os.environ
    raw=''.join('17 '+' '.join(map(str,w))+' 0\n' for i,w in rows).encode()
    b=sp.check_output([t/exe,*map(str,cfg[:3])],env=dict(os.environ,TWEAK=str(tweak)),input=raw)
    tail=[];unknown=overflow=leaves=nodes=0
    for (i,_),l in zip(rows,b.splitlines(),strict=True):
        if l==b'x':overflow+=1
        else:
            a=list(map(int,l.split()));assert len(a)==8 and 0<=a[-4]<=cap and a[1]<=width
            nodes+=a[-4]
            if a[-2:]==[0,1] and a[-4]<cap:continue
            if a[-2]:leaves+=1
            else:unknown+=1
        tail.append(i)
    dt=geo.cpu()-st
    print(exe,cfg,len(rows),len(tail),[overflow,unknown,leaves],dt,flush=True)
    return [len(rows),overflow,unknown,leaves,nodes,geo.sha(b),tail],dt
def save(name,q):
    f=D/(name+'.json')
    if '--record' in sys.argv:f.write_text(json.dumps(q)+'\n')
    else:assert q['checked']==json.loads(f.read_text())['checked']
def comparison(t,f,n):
    nw,ids,w=prepare(f,n);data=[]
    for cfg in [[160000,18,0,0],[120000,18,2,0],[160000,20,0,0]]:
        result=[];times=[]
        for exe in ['gap','pack','opt','byte','quick']:
            q,dt=test(t,exe,w,cfg)
            result.append(q);times.append(dt)
        assert all(q==result[0] for q in result)
        data.append([cfg,result[0],times])
    save('benchmark',dict(checked=[nw,ids,n,[[cfg,q]for cfg,q,tt in data]],cpu=[tt for cfg,q,tt in data]))
if __name__=='__main__':
    if not __debug__:raise ValueError
    comparison(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))

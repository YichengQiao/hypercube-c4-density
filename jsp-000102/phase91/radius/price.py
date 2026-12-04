"""Bounded factor elimination on physical 59-square inputs."""
from generate import D,J,sp,sys,cpu,replace,Path,gzip,json
import os
sys.path.insert(0,str(J/'phase86/seven'))
import fuse
def prep(t,scalar=False):
    def stage(t,name,code):(t/(name+'.cpp')).write_text(code)
    fast=fuse.fast
    fast.gap.cc=fast.pack.cc=fast.geo.cc=stage
    fuse.build(t,'quick')
    fuse.make(t)
    fuse.nine.compile_scalar(t)
    for name in (['scalar'] if scalar else ['fused']):
        file=t/(name+'.cpp');s=file.read_text()
        s=replace(s,'n==17','n>=19&&n<=33')
        s=replace(s,'pool.size()==57','pool.size()==59')
        s=replace(s,'?-58:','?-60:')
        s=replace(s,'near=fitted.near;', (D/'grow.inc').read_text()+'\n near=fitted.near;')
        s=replace(s,'int tweak=atoi(getenv("TWEAK"));','int tweak=atoi(getenv("TWEAK"))%100;')
        file.write_text(s);sp.run(['g++','-std=c++20','-O3','-march=native',file,'-o',t/name],check=True)
def batch(exe,W,ids,cfg):
    env=dict(os.environ,FIRST_FIT='1',TWEAK=str(cfg[3]))
    assert 'CUBE48_EMIT_PLAN'not in env
    data=''.join(' '.join(map(str,[len(W[j]),*W[j],0]))+'\n'for j in ids)
    out=sp.check_output([exe,*map(str,cfg[:3])],text=True,input=data,env=env)
    return [[j,[] if r=='x'else list(map(int,r.split()))]for j,r in zip(ids,out.splitlines(),strict=True)]
def run(t,W,ids,cfg,scalar=False):
    rows=[];todo=[]
    for a in range(0,len(ids),512):
        x=batch(t/('scalar' if scalar else 'fused'),W,ids[a:a+512],cfg)
        rows.extend(x);todo.extend(i for i,u in x if not fuse.good(cfg,u))
    return [cfg,rows,todo]
if __name__=='__main__':
    t=Path(sys.argv[1]);op=sys.argv[2];st=cpu()
    if op=='prep':prep(t,'--scalar'in sys.argv)
    elif op=='pilot':
        words=[w for _,w in json.load(gzip.open(D/'geometry.gz'))['words']]
        n=min(len(words),int(sys.argv[3]))
        idx=[(2*i+1)*len(words)//(2*n)for i in range(n)]
        cfg=[40000,19,1,4]
        a=run(t,words,idx,cfg)
        print(len(words),len(idx),len(a[-1]))
    else:raise ValueError
    print(cpu()-st,flush=True)

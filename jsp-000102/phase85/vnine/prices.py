from pathlib import Path
import sys
HERE85=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE85.parent/'high17'))
from screen import *
import os
def fast(t):
    src=(t/'price.cpp').read_text()
    def change(a,b):
        nonlocal src
        assert src.count(a)==1
        src=src.replace(a,b)
    change('  auto bit=', '  int changed[2048]={};for(auto e:sw)changed[e]=1;auto bit=')
    change('int(sw.contains(edge(x,i)))','changed[edge(x,i)]')
    change('  reverse(B.begin()','  if(answer<1){cout<<answer<<" "<<width<<" 0 0 0 0 0 1\\n";continue;}\n  reverse(B.begin()')
    change('for(int i=0;i<half;i++)accum[i]+=f.val[_pext_u32(i,mask)];',(HERE85/'packed.inc').read_text())
    q=t/'fv9';q.mkdir(exist_ok=True)
    (q/'w.cpp').write_text(src)
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',t,q/'w.cpp','-o',q/'price'],check=True)
def training(t):
    st=cpu()
    fast(t)
    rows=json.load(gzip.open(t/'nine.gz'))['words'][::701]
    for style in (0,1,2,3):
        for width in (16,18,20):
            cfg=[60000,width,style,0]
            s=cpu()
            ans=runprice(t/'fv9',rows,cfg)
            print(cfg,Counter('x' if len(r)==1 else 'direct' if r[0]<=0 else 'refined' if wedge.good(cfg,r)else'open'for r in ans),cpu()-s,flush=True)
    print('cpu',cpu()-st)
def go(t,cfg,budget):
    st=cpu()
    W=json.load(gzip.open(t/'nine.gz'))['words']
    out=t/'fv9'/('records-'+'-'.join(map(str,cfg))+'.gz')
    covered=set()
    for f in (t/'fv9').glob('records*.gz'):
        obj=json.load(gzip.open(f))
        covered.update(i for i,r in obj['rows'] if f==out or wedge.good(obj['cfg'],r))
    ids=[i for i in range(len(W)) if i not in covered]
    acc=json.load(gzip.open(out))['rows']if out.exists() else []
    count=0
    for a in range(0,len(ids),512):
        if cpu()-st>budget:break
        cur=ids[a:a+512]
        rs=runprice(t/('direct' if cfg[0]==1 else 'fv9'),[W[i]for i in cur],cfg)
        acc.extend(zip(cur,rs,strict=True));count+=sum(wedge.good(cfg,r)for r in rs)
        if not a%4096:
            print(a,len(ids),count,cpu()-st,flush=True)
    out.write_bytes(gzip.compress(json.dumps(dict(cfg=cfg,rows=acc)).encode(),compresslevel=1,mtime=0))
    print('rows',len(acc),'success',count,'cpu',cpu()-st,flush=True)
if __name__=='__main__':
    t=Path('/tmp/high85')
    if len(sys.argv)==1:training(t)
    else:go(t,list(map(int,sys.argv[2:])),int(sys.argv[1]))

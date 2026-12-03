"""One reproducible sweep with full outputs and optional bounded discovery."""
import argparse,os,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
P=HERE.parents[1]/"phase85"
sys.path.insert(0,str(P/"fast17"))
import nine,fast,byte,planner
from nine import geo,sp,gzip,json,good
def load(path,v):
    b=gzip.decompress(Path(path).read_bytes())
    d=json.loads((P/'open17'/f'{v}.json').read_bytes())['checked']
    assert geo.sha(b)==d['sha'] and len(b)==d['size']
    W=json.loads(b)['words']
    assert len(W)==d['classes'] and all(a==v and len(w) in (17,19,21)for a,w in W)
    return [w for a,w in W]
def payload(words,ids):
    return ''.join('17 '+' '.join(map(str,words[i]))+' 0\n'for i in ids).encode()
def run(exe,words,ids,cfg,seconds=None):
    st=geo.cpu();rows=[];tail=[]
    env=dict(os.environ,TWEAK=str(cfg[3]),FIRST_FIT='1')
    assert 'CUBE48_EMIT_PLAN' not in env and len(set(ids))==len(ids)
    assert all(i>=0 and len(words[i])==17 for i in ids)
    for j in range(0,len(ids),512):
        js=ids[j:j+512]
        data=sp.check_output([exe,*map(str,cfg[:3])],input=payload(words,js),env=env)
        for i,r in zip(js,data.splitlines(),strict=True):
            a=[] if r==b'x' else list(map(int,r.split()))
            rows.append([i,a])
            if not good(cfg,a):tail.append(i)
        if seconds and geo.cpu()-st>=seconds:break
        if j%8192==0: print(len(rows),len(tail),geo.cpu()-st,flush=True)
    return dict(checked=[cfg,rows,tail],cpu=geo.cpu()-st)
def build(t,kind):
    if kind=='scalar':fast.gap.make(t);nine.compile_scalar(t)
    else:fast.build(t);byte.build_byte(t);planner.make_plan(t)
    return t/kind
def main():
    if not __debug__:raise ValueError
    p=argparse.ArgumentParser()
    p.add_argument('v',type=int,choices=(5,7));p.add_argument('words',type=Path)
    p.add_argument('receipt',type=Path)
    p.add_argument('--exe',type=Path)
    p.add_argument('--cfg',type=int,nargs=4,default=[90000,19,1,0])
    p.add_argument('--record',action='store_true');p.add_argument('--seconds',type=float)
    p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int)
    p.add_argument('--prior',type=Path)
    p.add_argument('--scalar',action='store_true')
    a=p.parse_args()
    with tempfile.TemporaryDirectory()as tmp:
        W=load(a.words,a.v)
        allids=[i for i,w in enumerate(W)if len(w)==17]
        if a.prior:allids=json.load(gzip.open(a.prior))['checked'][2]
        exe=a.exe or build(Path(tmp),'scalar' if a.scalar else 'quick')
        if a.record:
            ids=allids[a.start:][:a.count]
            assert ids
            x=run(exe,W,ids,a.cfg,a.seconds);x.update(v=a.v,start=a.start)
            with a.receipt.open('xb')as f:f.write(gzip.compress(json.dumps(x).encode(),mtime=0))
        else:
            x=json.load(gzip.open(a.receipt))
            assert x['v']==a.v
            cfg,rows,tail=x['checked'];ids=allids[x['start']:][:len(rows)]
            assert [i for i,r in rows]==ids
            y=run(exe,W,ids,cfg);assert y['checked']==x['checked']
        print('tested',len(x['checked'][1]),'undecided',len(x['checked'][2]),'cpu',x['cpu'])
if __name__=='__main__':main()

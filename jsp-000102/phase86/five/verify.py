"""Standalone verifier for the five-incidence price chain."""
from pilot import *
import argparse,tempfile
def chain():
    locks={}
    def read(f):
        p=gzip.decompress(f.read_bytes())
        locks[f.name]=hashlib.sha256(p).hexdigest()
        return json.loads(p)['checked']
    def checked(ids,cfg,z):
        assert len(ids)==len(z['data']) and z['cfg']==cfg
        assert z['tail']==[i for i,r in zip(ids,z['data'])if not good(r,cfg)]
        stages.append([cfg,list(zip(ids,z['data'],strict=True))])
        return z['tail']
    stages=[];first=[];summ=[]
    for j in range(8):
        z=read(P/f'first{j:02d}.json.gz')
        ids=range(j*10000,(j+1)*10000)
        assert ids.start==z['start'] and ids.stop==z['end']
        first.extend(checked(ids,[12000,19,1,4],z))
    assert len(first)==8432
    summ.append(dict(cfg=[12000,19,1,4],tested=80000,tail=len(first)))
    work=list(range(80000,246924))
    for k in range(99):
        fs=sorted(P.glob(f'w{k:02d}-*.gz'))
        if not fs:break
        cfg=None
        assert len(fs)==(len(work)+9999)//10000
        tail=[]
        for j,f in enumerate(fs):
            z=read(f)
            if cfg is None:cfg=z['cfg']
            assert z['ids']==work[j*10000:(j+1)*10000]
            tail.extend(checked(z['ids'],cfg,z))
        summ.append(dict(cfg=cfg,tested=len(work),tail=len(tail)))
        work=(first if k==0 else [])+tail
    assert k>0 and set(f.name for f in P.glob('w??-*.gz'))<=set(locks)
    assert work==[]
    ids=[i for c,rows in stages for i,r in rows if good(r,c)]
    assert sorted(ids+work)==list(range(246924))
    result=dict(prices=summ,closed=len(ids),tail=work,sha256_plain=locks,
                nodes=sum(r[4]for c,rows in stages for _,r in rows if r is not None))
    return result,stages
def check(x,rows,w,c):
    n=0
    for s in range(0,len(rows),512):
        ids,r=zip(*rows[s:s+512])
        rs=test(x,ids,c,w)
        assert rs==list(r),(c,ids[0])
        n+=len(ids)
    return n
def main():
    if not __debug__:raise ValueError('Assertions required')
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path,nargs='?')
    parser.add_argument('--fused',action='store_true')
    modes=parser.add_mutually_exclusive_group()
    for mode in ['ledger','sample','scalar','all']:
        modes.add_argument('--'+mode,action='store_true')
    ns=parser.parse_args()
    start=cpu();wall=time.monotonic()
    result,stages=chain()
    assert result==json.loads((P/'certified.json').read_bytes())
    print(result['prices'])
    print('closed',result['closed'],'remaining',len(result['tail']),'nodes',result['nodes'],flush=True)
    if ns.ledger:return
    if ns.directory is None:parser.error('Pass the directory containing 5.gz')
    W=load(ns.directory)
    sys.path.insert(0,str(J/'phase85/fast17'))
    import fast,byte,planner,nine
    with tempfile.TemporaryDirectory()as tmp:
        t=Path(tmp)
        if ns.sample or ns.scalar:
            fast.gap.make(t);nine.compile_scalar(t);exe=t/'scalar'
        else:
            fast.build(t);byte.build_byte(t);planner.make_plan(t);exe=t/'quick'
            if ns.fused:
                sys.path.insert(0,str(P.parent/'seven'))
                import fuse
                fuse.make(t);exe=t/'fused'
        n=0
        for c,rows in stages:
            if ns.sample:
                if len(rows)<=40:rows=[(i,r) for i,r in rows if good(r,c)]
                else:rows=rows[::max(1,(len(rows)+23)//24)]
            elif not ns.all:
                rows=[(i,r)for i,r in rows if good(r,c)]
            n+=check(exe,rows,W,c)
            print(c,len(rows),n,round(cpu()-start,3),flush=True)
        print(n,'worker',exe.name)
    print('CPU seconds',round(cpu()-start,3),'elapsed',round(time.monotonic()-wall,3),
          'peak child KiB',resource.getrusage(-1).ru_maxrss)
if __name__=='__main__':main()

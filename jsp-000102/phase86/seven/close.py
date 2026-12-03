"""Continue from the ordered first-pass chunks without changing any receipt."""
from sweep import *
def start():
    d=json.load(gzip.open(P/'open17/identified.gz'))['checked'][1]
    assert d['v']==7 and d['short']==243285
    long={i for i,k in d['pairs']}
    assert len(long)==7
    return [i for i in range(243292)if i not in long]
def loadrec(file):
    f=HERE/(file+'.gz')
    raw=gzip.decompress(f.read_bytes());x=json.loads(raw)
    cfg,r,end=x['checked']
    assert [i for i,a in r if not good(cfg,a)]==end
    direct=sum(1 for i,a in r if good(cfg,a)and a[0]<=0)
    return cfg,r,end,dict(name=file,sha=geo.sha(raw),cfg=cfg,count=len(r),kept=len(end),direct=direct,cpu=x['cpu'])
def chain():
    ids=start();nextids=[];base=0
    for file in ('initial','next','finish'):
        cfg,r,end,h=loadrec(file)
        assert [i for i,a in r]==ids[base:base+len(r)]
        base+=len(r);nextids.extend(end)
        yield cfg,r,end,h
    assert base==len(ids)
    k=1
    while (HERE/f'w{k}.gz').exists():
        cfg,r,end,h=loadrec(f'w{k}')
        assert [i for i,a in r]==nextids
        nextids=end
        yield cfg,r,end,h
        k+=1
    assert k-1==len(list(HERE.glob("w*.gz")))
def plan():
    seq=list(chain())
    ids=sum([end for cfg,r,end,h in seq],[]) if len(seq)==3 else seq[-1][2]
    return ids,seq
def main():
    if not __debug__:raise ValueError
    p=argparse.ArgumentParser()
    p.add_argument('words',type=Path);p.add_argument('exe',type=Path)
    p.add_argument('cfg',nargs=4,type=int);p.add_argument('--record',action='store_true')
    p.add_argument('--test',type=int)
    a=p.parse_args()
    assert a.record != bool(a.test)
    W=load(a.words,7);ids,seq=plan();k=len(seq)-2
    if a.test:ids=ids[::max(1,len(ids)//a.test)]
    print('phase',k,'input',len(ids),flush=True)
    x=run(a.exe,W,ids,a.cfg)
    if a.record:
        with (HERE/f'w{k}.gz').open('xb')as f:f.write(gzip.compress(json.dumps(x).encode(),mtime=0))
    print('phase',k,'open',len(x['checked'][2]),'CPU',x['cpu'])
if __name__=='__main__':main()

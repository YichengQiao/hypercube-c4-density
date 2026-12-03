"""Assemble the separately evaluated three chunks of w1."""
from close import *
def merge(t):
    data=[json.load(gzip.open(t/(s+'.gz')))for s in ('initial','next','finish')]
    cfg=[160000,21,1,4]
    ids,seq=plan();assert len(seq)==3
    for x,(c,r,end,h) in zip(data,seq,strict=True):
        u,ys,left=x['checked']
        assert u==cfg and end==[i for i,a in ys]
        assert left==[i for i,a in ys if not good(u,a)]
    grouped=[cfg]+[sum([x['checked'][k]for x in data],[])for k in (1,2)]
    x=dict(checked=grouped,cpu=sum(x['cpu']for x in data))
    with (HERE/'w1.gz').open('xb')as f:f.write(gzip.compress(json.dumps(x).encode(),mtime=0))
    print(len(grouped[1]),len(grouped[2]),x['cpu'])
if __name__=='__main__':merge(Path(sys.argv[1]))

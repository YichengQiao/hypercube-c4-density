"""Replay only successful plans by default. Full and scalar checks are optional."""
from close import *
import fuse

def subsets(seq):
    # Include all successful rows in stages with at most 64 successes.
    result=[]
    for c,rows,e,h in seq:
        r=[(i,a)for i,a in rows if good(c,a)]
        n=min(64,len(r))
        result.append([r[k*len(r)//n]for k in range(n)])
    return result

def physical(w):
    assert len(set(w))==len(w)==17
    odd=set()
    for e in w:
        x,i=divmod(e,8)
        assert 0<=x<256 and not (x>>i)&1
        for j in range(8):
            if j==i:continue
            f=(x&~(1<<j),min(i,j),max(i,j))
            odd.symmetric_difference_update([f])
    assert len(odd)==57 and min(sum(v in (a,b)for x,a,b in odd)for v in range(8))==7

def main():
    if not __debug__:raise ValueError
    p=argparse.ArgumentParser()
    p.add_argument('--words',type=Path);p.add_argument('--sample',action='store_true')
    p.add_argument('--record',action='store_true')
    p.add_argument('--summary',action='store_true')
    p.add_argument('--all',action='store_true')
    p.add_argument('--kind',choices=('quick','fused','scalar'))
    a=p.parse_args()
    ids,seq=plan();gr=subsets(seq)
    si=[i for group in gr for i,x in group]
    if a.words:
        W=load(a.words,7)
        assert [i for i,w in enumerate(W)if len(w)==17]==start()
        ws=[W[i]for i in si]
    else:
        assert a.sample or a.summary
        ws=json.load(gzip.open(HERE/'samples.gz'))
        W=dict(zip(si,ws,strict=True))
    for w in ws:physical(w)
    q=dict(sources=[h for c,r,e,h in seq],tail=ids,
           sample_count=len(ws),sample_sha=geo.sha(json.dumps(ws).encode()))
    for h in q['sources']:print(h['name'],h['count'],h['kept'],h['cpu'],flush=True)
    print('unresolved',len(ids))
    if a.record:
        assert a.words and a.sample and not a.summary and a.kind in (None,'scalar')
    else:assert q==json.loads((HERE/'ledger.json').read_bytes())['checked']
    if a.summary:return
    st=geo.cpu()
    with tempfile.TemporaryDirectory()as tmp:
        t=Path(tmp);kind=a.kind or ('scalar' if a.sample else 'fused')
        exe=build(t,'scalar'if kind=='scalar'else'quick')
        if kind=='fused':fuse.make(t);exe=t/'fused'
        for (c,rows,end,h),sel in zip(seq,gr,strict=True):
            r=sel if a.sample else rows if a.all else [(i,u)for i,u in rows if good(c,u)]
            if r:
                y=run(exe,W,[i for i,a in r],c)['checked'][1]
                assert [(i,a)for i,a in y]==[(i,a)for i,a in r]
    dt=geo.cpu()-st
    print('verified',kind,'CPU',dt)
    if a.record:
        with (HERE/'samples.gz').open('xb')as f:f.write(gzip.compress(json.dumps(ws).encode(),mtime=0))
        with (HERE/'ledger.json').open('x')as f:json.dump(dict(checked=q,cpu=dt),f,indent=1)
if __name__=='__main__':main()

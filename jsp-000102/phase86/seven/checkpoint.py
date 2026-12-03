"""Track the physical index of every undecided seven-crossing word."""
from sweep import *
def read():
    d=json.load(gzip.open(P/'open17/identified.gz'))['checked'][1]
    assert d['v']==7 and d['short']==243285
    long={i for i,k in d['pairs']};assert len(long)==7
    allids=[i for i in range(243292) if i not in long]
    raw=gzip.decompress((HERE/'initial.gz').read_bytes())
    x=json.loads(raw)
    assert x['v']==7 and x['start']==0
    cfg,rows,tail=x['checked']
    assert cfg==[42000,19,1,4]
    assert [i for i,a in rows]==allids[:len(rows)]
    assert [i for i,a in rows if not good(cfg,a)]==tail
    rest=tail+allids[len(rows):]
    assert rest==sorted(set(rest))
    digest=geo.sha(''.join(f'{i}\n'for i in rest).encode())
    q=dict(sha=geo.sha(raw),tested=len(rows),attempted_open=len(tail),
           direct=sum(1 for i,a in rows if good(cfg,a) and a[0]<1),
           closed=len(rows)-len(tail),untested=len(allids)-len(rows),
           left=len(rest),left_sha=digest)
    print(q)
    return q,cfg,rows,rest
def main():
    if not __debug__:raise ValueError
    p=argparse.ArgumentParser()
    p.add_argument('--words',type=Path);p.add_argument('--record',action='store_true')
    p.add_argument('--sample',action='store_true');p.add_argument('--ids',type=Path)
    a=p.parse_args()
    q,cfg,r,rest=read()
    idx=[r[k*len(r)//128]for k in range(128)]
    f=HERE/'check.json'
    if a.words:
        W=load(a.words,7)
        sample=[W[i]for i,x in idx]
    else:sample=json.loads(f.read_bytes())['checked']['sample']
    q['sample']=sample
    if a.record:assert a.words and a.sample
    else:assert q==json.loads(f.read_bytes())['checked']
    if a.ids:
        with a.ids.open('xb')as h:h.write(''.join(f'{i}\n'for i in rest).encode())
    if a.sample:
        st=geo.cpu()
        with tempfile.TemporaryDirectory()as tmp:
            exe=build(Path(tmp),'scalar')
            W={i:w for (i,_),w in zip(idx,sample,strict=True)}
            y=run(exe,W,list(W),cfg)
            assert y['checked'][1]==idx
        dt=geo.cpu()-st
        print('scalar controls',len(idx),'CPU',dt)
        if a.record:
            with f.open('x')as h:json.dump(dict(checked=q,cpu=dt),h)
if __name__=='__main__':main()

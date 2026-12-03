from nine import *
locks={
    "geometry":"19466df35910e5d7f16be80ed117cffdaf15e56686e6d623b834259aac1c3739",
    "decisions":"a37b3c0b8f5ced4cd764bebfe13be40d3d81ff2bd3804cd3457b0f4d462b180c",
    "tail":"4da65b0be3ab375fea6d926679dbd2801b548b7454ad9799dcc1b9848baab6b7"}
def read():
    for name,d in locks.items():
        assert geo.sha(gzip.decompress((B/(name+'.json.gz')).read_bytes()))==d
    v=json.load(gzip.open(B/'decisions.json.gz'));cfg=v['cfg'];a=v['rows']
    assert cfg==[1,20,0,0] and len(a)==75973
    assert all(i==j for i,(j,r)in enumerate(a))
    ids=[i for i,r in a[:-1] if not(good(cfg,r) and r[0]<=0)]
    assert ids==residual(0) and len(ids)==26208
    seq=[]
    for k in range(len(list(D.glob('wave*.gz')))):
        cfg,rows,end=get(k);assert cfg==cfgs[k]
        assert [i for i,r in rows]==ids
        assert [i for i,r in rows if not good(cfg,r)]==end
        keep=[(i,r)for i,r in rows if good(cfg,r)]
        seq.append(keep);ids=end
        print(k,len(rows),len(keep),len(end))
    return ids,seq
def terminal_check(t,exe):
    """Recheck only successful plans against archived per-row outputs."""
    ids,seq=read()
    w=load();assert 'CUBE48_EMIT_PLAN'not in os.environ
    for k,js in enumerate(seq):
        c=cfgs[k];env=dict(os.environ,TWEAK=str(c[3]))
        env.pop('FIRST_FIT',None)
        if k<=2:env['FIRST_FIT']='1'
        for j in range(0,len(js),1024):
            cur=js[j:j+1024]
            b=''.join('17 '+' '.join(map(str,w[i][1]))+' 0\n' for i,r in cur).encode()
            p=sp.check_output([t/exe,*map(str,c[:3])],input=b,env=env)
            for (i,r),s in zip(cur,p.splitlines(),strict=True):
                assert list(map(int,s.split()))==r and good(c,r)
    return ids
if __name__=='__main__':
    if not __debug__:raise ValueError
    read()

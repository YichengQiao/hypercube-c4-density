from top import *
import tempfile
def test(t,mode,save):
    st=cpu();x=load();plans=[];ids=list(range(22126));n=[len(ids)]
    for c,r,tail in x['rounds']:
        assert [i for i,v in r]==ids
        assert [i for i,v in r if not pr.fuse.good(c,v)]==tail
        plans.append((c,[[i,v]for i,v in r if pr.fuse.good(c,v)]))
        ids=tail;n.append(len(ids))
    assert not ids and not x['left']
    a=dict(sha=sha(pr.gzip.decompress((P/'results.gz').read_bytes())),counts=n)
    report=dict(checked=a,mode=mode)
    if mode!='check':
        g,w=geometry(t);assert g==x['geometry'] and n[0]==len(w)
        sys.path.insert(0,str(J/'phase83'))
        from audit83 import build
        inc,side,axes=build()
        for W in w:
            d=0
            assert len(set(W))==17 and sum(i<1024 for i in W)==6 and all(i%8!=7 for i in W)
            for e in W:d^=inc[e]
            assert d.bit_count()==59 and min((d&b).bit_count()for b in axes)==(d&axes[7]).bit_count()==5
            assert (d&side[7][0]).bit_count()>=26
        report['geometry']=cpu()-st
        for scalar in ([False,True]if mode=='all'else [True]):
            ss=cpu();pr.prep(t,scalar);cnt=0
            for c,passed in plans:
                if scalar:passed=passed[::max(1,len(passed)//25)]
                a1=pr.run(t,w,[i for i,v in passed],c,scalar)
                assert not a1[-1]
                if not scalar:assert a1[1]==passed
                cnt+=len(passed)
            report['scalar'if scalar else 'full']=[cnt,cpu()-ss]
    report['cpu']=cpu()-st
    print(report)
    f=P/'cold.json'
    if save:f.write_text(json.dumps(report,indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==a
if __name__=='__main__':
    assert __debug__
    mode=sys.argv[1]if len(sys.argv)>1 else 'all'
    assert mode in ('check','sample','all')
    with tempfile.TemporaryDirectory()as t:test(Path(t),mode,'--cost'in sys.argv)

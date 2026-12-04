import tempfile
import pilot,classify,audit
from scores import *
def read():
    a=gzip.decompress((D/'scores.gz').read_bytes())
    q=json.loads((D/'scores.json').read_bytes())
    bins=[[]for _ in q['counts']];nodes=0
    assert sha(a)==q['sha'] and len(a)==121641*B.size
    for i,(p,*r)in enumerate(B.iter_unpack(a)):
        assert not p or pr.fuse.good(q['plans'][p-1],r+[0,1])
        bins[p].append(i);nodes+=r[4]
    assert nodes==q['nodes'] and list(map(len,bins))==q['counts']
    assert not q['left'] and [i for i,k in q['exceptional']]==bins[0]
    print(q['sha'],q['counts'],q['nodes'],flush=True)
    return q,bins,a

def test(t,mode,record=False):
    st=cpu()
    q,b,a=read()
    if mode=='check':return
    steps={}
    if mode in ('all','cold','geometry'):
        for tag in ('37','27','18','17'):pilot.test(t,tag,False)
        classify.run(t,False)
        audit.audit(t)
        steps['geometry']=cpu()-st
    w=words(t)
    assert all(sparse(w[i])[1]>=14 and sparse(w[i])[0]==k for i,k in q['exceptional'])
    assert load(D/'exceptions.gz')==[[i,k,list(map(int,w[i].split()))]for i,k in q['exceptional']]
    if mode=='all':
        ss=cpu();pr.prep(t)
        for j,c in enumerate(q['plans'],1):
            for i in range(0,len(b[j]),10000):
                _,rr,left=pr.work(t,w,b[j][i:i+10000],c)
                assert not left
                for k,v in rr:assert tuple(v[:6])==B.unpack_from(a,B.size*k)[1:]
        steps['all']=cpu()-ss
    if mode in ('cold','all','scalar'):
        ss=cpu();pr.prep(t,True);n=0
        for j,c in enumerate(q['plans'],1):
            ids=b[j][::max(1,len(b[j])//36)]
            _,rr,left=pr.work(t,w,ids,c,True)
            assert not left;n+=len(ids)
        steps['scalar']=cpu()-ss;steps['checks']=n
    print(steps,flush=True)
    if record:(D/(mode+'.json')).write_text(json.dumps(steps,indent=1)+'\n')
if __name__=='__main__':
    assert __debug__
    mode=sys.argv[1] if len(sys.argv)>1 else 'cold'
    assert mode in ('check','all','geometry','cold','scalar')
    if mode=='scalar':test(Path(sys.argv[2]),mode,'--cost'in sys.argv)
    else:
        with tempfile.TemporaryDirectory()as t:test(Path(t),mode,'--cost'in sys.argv)

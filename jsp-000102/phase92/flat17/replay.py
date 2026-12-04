import prefix,tempfile
from lift import *
def load(p):return json.load(pr.gzip.open(p))
def seal(t):
    q=dict(first=[load(t/f'h{i}.gz')for i in (19,22,23,24)],
           last=[load(t/f'j{i}.gz')for i in range(2)],lifts=load(t/'lift.gz')[0])
    pr.store(D/'decisions.gz',q)
def replay(t,mode,save):
    st=cpu();q=load(D/'decisions.gz')
    runs={};times={};checked={}
    for name in ('first','last'):
        ids=None;runs[name]=rr=[];counts=[];nodes=0
        for h in q[name]:
            c,r,tail=h['checked']
            keys=[i for i,_ in r]
            if ids is None:
                ids=keys;counts=[len(keys)];checked[name+'ids']=keys
            assert keys==ids==sorted(set(ids))
            assert [i for i,v in r if not pr.fuse.good(c,v)]==tail
            passed=[(i,v) for i,v in r if pr.fuse.good(c,v)]
            nodes+=sum(v[4]for i,v in passed)
            rr.append([c,passed]);counts.append(len(tail));ids=tail
        checked[name]=dict(counts=counts,nodes=nodes,tail=ids)
    assert not checked['last']['tail']
    assert list(range(len(q['lifts'])))==checked['lastids']
    h={k:checked[k]for k in runs}
    h['sha']=hashlib.sha256(pr.gzip.decompress((D/'decisions.gz').read_bytes())).hexdigest()
    if mode!='check':
        prefix.run(t,False)
        W=key(t);assert list(W)==checked['firstids']
        labels,L=lift(t,checked['first']['tail'],W)
        assert list(map(list,labels))==q['lifts']
        times['geometry']=cpu()-st
        for name,ww,build in [('first',W,makeprice),('last',L,pr.prep)]:
            ss=cpu();n=0
            for scalar in ([False,True]if mode=='all'else [True]):
                build(t,scalar)
                for c,passed in runs[name]:
                    if scalar:passed=passed[::max(1,len(passed)//10)];n+=len(passed)
                    x=pr.run(t,ww,[i for i,v in passed],c,scalar)
                    assert not x[-1]
                    if not scalar:assert x[1]==[[i,v]for i,v in passed]
            times[name]=[n,cpu()-ss]
    out=dict(checked=h,times=times,mode=mode,cpu=cpu()-st)
    print(out,flush=True);p=D/'cold.json'
    if save:p.write_text(json.dumps(out,indent=1)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==h
if __name__=='__main__':
    assert __debug__
    mode=sys.argv[1]if len(sys.argv)>1 else 'all'
    if mode=='seal':seal(Path(sys.argv[2]))
    else:
        assert mode in ('check','sample','all')
        with tempfile.TemporaryDirectory()as t:replay(Path(t),mode,'--cost'in sys.argv)

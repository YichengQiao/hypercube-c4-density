import geo91
from seal import *
import tempfile
def cards(t):
    J=T.parents[1];sys.path.insert(0,str(J/'phase83'))
    from audit83 import build
    inc,side,axes=build();ctr=Counter()
    with (t/'words').open('rb') as lines:
        for raw in lines:
            w=set(map(int,raw.split()));z=0
            assert len(w)==17 and all(e%8!=7 for e in w)
            for e in w:z^=inc[e]
            assert z.bit_count()==59 and min((z&a).bit_count()for a in axes)==(z&axes[7]).bit_count()==3
            a={e for e in w if e<1024};b={e-1024 for e in w if e>=1024}
            assert len(a&b)==7
            ctr[min(len(a),len(b)),(z&side[7][int(len(b)<len(a))]).bit_count()]+=1
    d=json.loads((T/'geo.json').read_bytes())['checked']
    assert ctr=={(r[0],r[1]):r[6] for r in d[0] if r[6]}
    print("physical cards",sum(ctr.values()),flush=True)
def runcheck(t,mode,record):
    start=cpu();st=start
    q,bins,a=read()
    assert not q['left']
    c=dict(digest=q['sha'],decisions=q['decisions'],nodes=q['nodes'])
    if mode=='check':print(c);return
    if mode in ('all','geometry','cold'):
        geo91.run(t);geo91.reroot(t);cards(t)
        c['geometry']=cpu()-st;st=cpu()
    w=W(t);m=mirror(t,w)
    extra=m+q['sparse']
    assert all(sparse(w[i])==k for i,k in extra)
    physical=[[i,k,list(map(int,w[i].split()))]for i,k in sorted(extra)]
    assert physical==load(T/'exceptions.gz')
    if mode in ('all','prices'):
        prep(t)
        for j,cfg in enumerate(q['plans'],1):
            for first in range(0,len(bins[j]),20000):
                ids=bins[j][first:first+20000];_,rr,left=work(t,w,ids,cfg)
                assert not left
                for i,val in rr:assert tuple(val[:6])==B.unpack_from(a,B.size*i)[1:]
                print('checked',j,first,len(ids),flush=True)
        c['prices']=cpu()-st;st=cpu()
    if mode in ('all','scalar','cold'):
        prep(t,True);n=0
        for j,cfg in enumerate(q['plans'],1):
            ids=bins[j][::max(1,len(bins[j])//120)]
            _,rr,left=work(t,w,ids,cfg,True)
            assert not left
            n+=len(ids)
        c['scalar_checks']=n;c['scalar']=cpu()-st
    c.update(cpu=cpu()-start,mode=mode)
    print(c,flush=True)
    if record:(T/(mode+'.json')).write_text(json.dumps(c,indent=2)+'\n')
if __name__=='__main__':
    assert __debug__
    mode=sys.argv[1] if len(sys.argv)>1 else 'cold'
    if mode=='exceptions':
        t=Path(sys.argv[2]);q,bins,a=read();w=W(t)
        d=[[i,k,list(map(int,w[i].split()))]for i,k in sorted(load(T/'mirror.gz')+q['sparse'])]
        store(T/'exceptions.gz',d)
    else:
        assert mode in ('check','all','geometry','cold','prices','scalar')
        save='--cost' in sys.argv
        if mode in ('prices','scalar'):runcheck(Path(sys.argv[2]),mode,save)
        else:
            with tempfile.TemporaryDirectory()as tmp:runcheck(Path(tmp),mode,save)

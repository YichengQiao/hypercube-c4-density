from pilot import *
from collections import Counter
def run(t,record):
    start=cpu();src=(J/'phase82/mid/key.cpp').read_text().replace('55>','59>').replace('==55)','==59)').replace('../radius/','../../phase82/radius/')
    (t/'key.cpp').write_text(src);cc(t/'key.cpp',t/'key')
    sys.path.insert(0,str(J/'phase83'))
    from audit83 import build
    inc,side,axes=build();src=[];labels=[]
    for tag in ('37','27','18','17'):
        for k,q,f in json.loads((D/(tag+'.json')).read_bytes())['checked']:
            b=(t/k).read_bytes();assert sha(b)==q[1]
            lines=b.splitlines(True);assert len(lines)==q[0]
            for l in lines:
                w=set(map(int,l.split()));d=0
                assert len(w)==17 and sum(e%8==7 for e in w)==int(tag[0])
                assert min(sum(e%8!=7 and e//1024==s for e in w)for s in (0,1))==int(tag[1])
                for e in w:d^=inc[e]
                assert d.bit_count()==59 and min((a&d).bit_count()for a in axes)==(axes[7]&d).bit_count()==5
            src+=lines;labels +=[tag]*len(lines)
    v=sp.check_output([t/'key'],input=b''.join(b'5 17 '+l for l in src))
    ids=list(map(int,v.split()))
    assert len(ids)==len(src) and all(0<=j<=i and ids[j]==j for i,j in enumerate(ids))
    keep=sorted(set(ids));b=b''.join(src[j]for j in keep)
    (t/'reps').write_bytes(b)
    obj=dict(ids=sha(v),words=sha(b),groups=Counter(labels[j]for j in keep))
    print(obj,cpu()-start,flush=True)
    p=D/'key.json'
    if record:p.write_text(json.dumps(dict(checked=obj,cpu=cpu()-start),indent=1)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==obj
if __name__=='__main__':
    assert __debug__
    run(Path(sys.argv[1]),'--record'in sys.argv)

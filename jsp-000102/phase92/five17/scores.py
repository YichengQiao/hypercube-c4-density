from pilot import D,J,Path,sys,json,cpu,sha
import struct,gzip
from collections import Counter
sys.path.insert(0,str(J/'phase91/tri17'))
import pricing as pr
B=struct.Struct('<BhBHHIB')
def load(p):return json.load(gzip.open(p))
def words(t):
    b=(t/'reps').read_bytes()
    assert sha(b)==json.loads((D/'key.json').read_bytes())['checked']['words']
    return b.splitlines()
def sparse(w):return Counter(int(x)%8 for x in w.split()).most_common(1)[0]
def go(t,c,first,last):
    w=words(t)
    for i in range(first,last):
        st=cpu()
        ids=[j for j in range(10000*i,min(10000*(i+1),len(w)))if sparse(w[j])[1]<14]
        x=pr.work(t,w,ids,c)
        print(i,len(ids),len(x[-1]),cpu()-st,flush=True)
        out=t/f'r{i}.gz';assert not out.exists()
        pr.store(out,dict(checked=x,cpu=cpu()-st))
def rounds(t):
    return [t/f'r{i}.gz'for i in range(13)]+sorted(t.glob('z*.gz'))
def collect(t):
    w=words(t);a=bytearray(len(w)*B.size);hist=[];cfg=[]
    exceptional=[[i,k]for i,z in enumerate(w) for k,n in [sparse(z)]if n>=14]
    left=set(range(len(w)))-{i for i,k in exceptional}
    for f in rounds(t):
        q=load(f);c,rr,tail=q['checked']
        assert all(i in left for i,_ in rr)
        assert tail==[i for i,v in rr if not pr.fuse.good(c,v)]
        hist.append([f.stem,c,len(rr),len(tail),q['cpu']])
        if len(rr)==len(tail):continue
        if c not in cfg:cfg.append(c)
        for i,v in rr:
            if pr.fuse.good(c,v):
                left.remove(i)
                B.pack_into(a,B.size*i,1+cfg.index(c),*v[:6])
    return w,a,hist,cfg,exceptional,sorted(left)
def tail(t,c):
    w,a,h,cfg,ex,left=collect(t)
    st=cpu();x=pr.work(t,w,left,c)
    print(len(left),len(x[-1]),cpu()-st,flush=True)
    out=t/f'z{len(h):04d}.gz';assert not out.exists()
    pr.store(out,dict(checked=x,cpu=cpu()-st))
def seal(t):
    w,a,h,cfg,ex,left=collect(t)
    bins=Counter(x[0]for x in B.iter_unpack(a));nodes=sum(x[5]for x in B.iter_unpack(a))
    print(ex[:1],bins,nodes,len(left),sum(x[4]for x in h))
    obj=dict(plans=cfg,shards=h,exceptional=ex,left=left,
             counts=[bins[i]for i in range(1+len(cfg))],nodes=nodes,sha=sha(a))
    (D/'scores.json').write_text(json.dumps(obj,indent=1)+'\n')
    (D/'scores.gz').write_bytes(gzip.compress(a,mtime=0))
if __name__=='__main__':
    assert __debug__
    t=Path(sys.argv[1]);op=sys.argv[2]
    if op=='prep':pr.prep(t)
    if op=='go':go(t,[58000,19,1,4],*map(int,sys.argv[3:]))
    if op=='tail':tail(t,list(map(int,sys.argv[3:])))
    if op=='seal':seal(t)

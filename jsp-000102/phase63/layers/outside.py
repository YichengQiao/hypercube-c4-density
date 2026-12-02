"""Invariant disjointness from the 11,115-class stage 56 pool. No canonicalizer required."""
from partners import generate
from cuts import P,ED
import gzip,json,hashlib,sys,time
def signature(w):
    deg=list(map(int.bit_count,w));axes=[]
    for i in range(7):
        n=sum((v>>i)&1 for v in w)//2
        lo=(sum(s for x,s in enumerate(deg) if not x>>i&1)-n)//2
        hi=sum(deg)//2-n-lo
        axes.append((n,min(lo,hi),max(lo,hi)))
    return tuple(sorted(axes)),tuple(deg.count(k) for k in range(8))
def word(g):
    a=bytearray(128)
    for k in g:
        x,y=ED[k];a[x]|=x^y;a[y]|=x^y
    return a
def run(record):
    start=time.process_time();group=generate();target={signature(word(g)) for b in group.values() for g in b}
    root=P.parents[1];files=[root/'phase60/tournament/representatives.txt.gz',root/'phase51/anchor-audit/seedbook.gz',root/'phase54/construct/new.json']
    reps=[bytes.fromhex(l.split()[0].decode()) for l in gzip.decompress(files[0].read_bytes()).splitlines()]
    seed=gzip.decompress(files[1].read_bytes());extra=json.loads(files[2].read_bytes())['rows'];n=len(reps)
    for i,(k,ds,_) in enumerate(extra):
        g=bytearray(seed[256*k:256*k+256])
        for c in ds:
            x,d=divmod(c,8);g[x]^=1<<d;g[x^1<<d]^=1<<d
        for d in range(8):
            low=(1<<d)-1
            for b in (0,1):reps.append(bytes((v&low)|((v>>(d+1))<<d) for x,v in enumerate(g) if (x>>d&1)==b))
    assert n==8254 and len(extra)==360
    old={signature(w) for w in reps if 596<=sum(map(int.bit_count,w))<=600}
    result=dict(public_inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
                tested=[n,len(extra)*16],distinct_sample_signatures=len(target),
                signature_hits={str(e):[j for j,g in enumerate(b) if signature(word(g)) in old] for e,b in group.items()})
    dest=P/'outside.json'
    if record:dest.write_text(json.dumps(dict(checked=result,cpu=round(time.process_time()-start,3)),indent=1)+'\n')
    else:assert result==json.loads(dest.read_bytes())['checked']
    print(result['signature_hits'])
if __name__=='__main__':run('--record' in sys.argv)

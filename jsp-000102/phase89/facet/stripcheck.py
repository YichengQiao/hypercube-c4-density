"""Check the ordered partial prisms in the actual labelled coordinate frame."""
from rect import *
def rec(l,force,a):
    def phys(v):
        return (v&15)|((v.bit_count()&1)<<4)
    def addr(v,t):
        z=phys(v)
        return z+(z>>l<<l)+(t<<l)
    e=set()
    for j,w in enumerate(a):
       for i in range(16):
          if w>>i&1:e.add(tuple(sorted((addr(j%16,j//16),addr(16+i,j//16)))))
    for j in range(32):
       if force>>j&1:e.add((addr(j,0),addr(j,1)))
    return e
def run(k,d):
 t=local.cpu();F=physical(k)
 a=json.load(gzip.open(HERE/f'list{k}-100.gz'))['checked']['rows']
 info=json.load(gzip.open(HERE/f'strip{k}.json.gz'))['checked']
 H=[edges(r[-6:])for r in a]
 live=[];counts=Counter()
 Fh=[[edges(split(f,s))for s in (0,1)]for f in F]
 for j,line in enumerate(info['pairs'].splitlines()):
    h,slack,force,*w=map(int,line.split());js,l,target,maxloss=info['records'][h]
    n,f,s,x,y,*_=a[js[0]]
    X=rec(l,force,w)
    assert len(X)==127-target+force.bit_count()
    assert all((p^q).bit_count()==1 for p,q in X)
    outer=64-len(independent(X&Fh[f][s],6,0)[0])
    for z in js:
       n,f,s,x,y,*_=a[z]
       counts['total']+=1
       if outer+y>43:continue
       counts['low']+=1
       if len(independent(X&H[z],6,0)[0])<38:continue
       counts['link']+=1
       fix={v for v in range(64)if F[f]>>v&1}
       ok,steps=decide([X&H[z],X&Fh[f][s],H[z]&Fh[f][1-s]],fix,500)
       counts['steps']+=steps
       if ok:live.append([j,z])
 check=dict(counts=dict(counts),live=live)
 print(counts,len(live),local.cpu()-t)
 f=HERE/f'check{k}.json.gz'
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=local.cpu()-t)).encode(),mtime=0))
 else:assert json.load(gzip.open(f))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))

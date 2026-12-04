from pathlib import Path
import gzip,json,subprocess as sp,sys,hashlib
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'phase83'))
def build():
    inc={};axes=[0]*8;l=0
    for i in range(8):
        for j in range(i):
            for x in range(256):
                if (x>>i | x>>j)&1:continue
                q=1<<l;l+=1
                axes[i]|=q;axes[j]|=q
                for y,k in [(x,i),(x,j),(x+(1<<i),j),(x+(1<<j),i)]:
                    e=8*y+k;inc[e]=inc.get(e,0)|q
    assert l==1792 and len(inc)==1024
    return inc,axes
inc,axes=build()
def physical(w,tag):
    W=set(w)
    assert len(w)==len(W)==15
    D=0;mask=0
    for e in W:D^=inc[e];mask^=1<<(e%8)
    assert D.bit_count()==59 and min((D&a).bit_count()for a in axes)==(D&axes[7]).bit_count()==5
    assert all((D&inc[e]).bit_count()<7 for e in W)
    z=sum(e%8==7 for e in W)
    n,m=sorted([sum(e%8!=7 and e//1024==b for e in W)for b in (0,1)])
    h=list(map(int,tag[1:].split('_')))
    if z:assert [z,n]==h[:2] and z+n+m==15
    else:assert mask.bit_count()==1 and h[0]==n and h[1]>=(28 if n==7 else 26)
def audit(sub,folder,scalar):
    d=P/sub
    g=json.loads((d/'geo.json').read_bytes())['data']
    r=json.load(gzip.open(d/'check.gz'))['checked']
    assert set(g)==set(r)
    data=[];n=args=sample=0
    for k,(a,b,m) in g.items():
        if folder:
            h=hashlib.sha256()
            with open(folder/k,'rb')as f:
                for j,l in enumerate(f):
                    h.update(l)
                    if j%811==0:
                        sample+=1
                        physical(list(map(int,l.split())),k)
            assert h.hexdigest()==b
        total=0
        for i,q,row,tail in r[k]:
            assert total==i and q>0 and q<=8192 and row[0]<=q
            total+=q;args+=row[1]
            assert row[3]==[[l-i,v]for l,w,v,y,x in tail]
            for l,w,v,y,x in tail:
                assert not x and i<=l<i+q
                physical(w,k)
                data.append([len(data),len(v),*w,*v])
        assert total==a;n+=a
    if scalar:
        t=''.join(' '.join(map(str,r))+'\n'for r in data)
        s=sp.check_output([scalar,'1','48'],input=t,text=True)
        for v,b in zip(data,s.splitlines(),strict=True):
            x,y,z=map(int,b.split())
            assert [x,y]==v[:2]
    print(sub,n,args,len(data),sample)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    for j,s in enumerate(['five15','flat15'],1):
        audit(s,Path(sys.argv[j])if len(sys.argv)>1 else None,sys.argv[3]if len(sys.argv)>3 else None)

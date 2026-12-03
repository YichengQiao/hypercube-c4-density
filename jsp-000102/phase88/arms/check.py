"""Check branch closure, including every deeper query with the original worker."""
from pathlib import Path
import sys,json,gzip,tempfile,time,resource,subprocess as sp,hashlib
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase80/connected'))
import field
def read(k):return json.loads((D/k).read_bytes())
def sha(x):return hashlib.sha256(x).hexdigest()
def summary():
    deep=[];out={}
    for name in ['large','15','16','17']:
        l=read(name+'.json');k=l['checked'][0][-1];p=read('independent-'+name+'.json')
        assert p['checked'][1][0]==k
        z=json.load(gzip.open(D/(name+'.gz')))
        cms=0;src=0
        for row in ['25','26','35','36']if name=='large'else[name]:
            obj=read('geo'+row+'.json');cms+=obj['cpu']
            for a,b,c in obj['checked'].values():src+=a[3]if name=='large'else a[-1]
        assert src==sum(p['checked'][1][-2:])
        n=m=t=r=0
        for i,size,q,left in z['checked']:
            assert i==n and size==min(k-n,8192)
            n+=size;m+=q[1];t+=q[2]
            for (j,ms),(u,w,x,count,live)in zip(q[3],left,strict=True):
                assert u==i+j and x==ms and not live and 0<=j<size
                deep.append([w,ms,count]);r+=len(ms)
        assert n==k
        out[name]=dict(charts=n,masks=m,first_nodes=t,retries=r,
                       cpu=round(cms+l['cpu']+p['cpu']+z['cpu'],3))
    return out,deep
def main():
    out,deep=summary()
    c=field.src.replace('defects==53','defects==57')
    data=''.join(' '.join(map(str,[i,len(q),*w,*q]))+'\n'for i,(w,q,k)in enumerate(deep)).encode()
    with tempfile.TemporaryDirectory()as td:
        t=Path(td)
        sp.run(['g++','-march=native','-std=c++20','-O3','-x','c++','-','-o',t/'field'],input=c.encode(),check=True)
        b=sp.check_output([t/'field','1','48'],input=data)
    nodes=0
    for i,(u,z)in enumerate(zip(deep,b.splitlines(),strict=True)):
        j,n,k=map(int,z.split());assert i==j and n==len(u[1])
        nodes+=k
    obj=dict(coverage=out,scalar=dict(words=len(deep),fast=sum(u[2]for u in deep),nodes=nodes,input=sha(data),output=sha(b)))
    print(obj)
    if '--record'in sys.argv:(D/'check.json').write_text(json.dumps(obj,indent=1)+'\n')
    else:assert read('check.json')==obj
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    main()

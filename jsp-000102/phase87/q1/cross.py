"""Couple the two possible choices of the second cut (both have size 40)."""
from prep import *
Q1DIR=HERE
def coupled(d,kind,pre,r):
 m,book,cs,L=data(d,kind,pre);idx={x:i for i,x in enumerate(book)}
 s=old.source().decode().split('struct Pl{Graph')[0]+(Q1DIR/'tiles.cpp').read_text()
 old.compile(d,s.encode())
 block=[tuple(map(int,x.split()))for x in sp.check_output([d/'scan']).splitlines()]
 print('tiles',len(block),flush=True)
 assert set(x[:5]for x in block)==set(book)
 with (d/'mat').open('w')as f:
    print(len(book),len(block),len(m),len(cs),file=f)
    for q in book:print(*q,file=f)
    for u in block:print(idx[u[:5]],*u[5:],file=f)
    for u in m:print(*(idx[v]for v in u[:4]),*u[6],file=f)
    assert len(r)==len(cs)
    for i,line in enumerate(r):
       k,*ix=map(int,line.split());assert i==k
       print(len(ix),file=f)
       for j in ix:
          a,b,c,e=[p[v]for p,v in zip(L[i],m[j])]
          print(j,a+c,b+e,file=f)
 old.compile(d,(Q1DIR/'cross.cpp').read_bytes())
 with (d/'mat').open('r')as f:out=sp.check_output([d/'scan'],stdin=f)
 return out
def unpack(out):
 P=[]
 for i,line in enumerate(out.splitlines()):
    z=list(map(int,line.split()));assert z[0]==i and len(z)%3==1
    P.append({j:(x,y)for j,x,y in zip(z[1::3],z[2::3],z[3::3])})
 return P
def main(d):
 t=cpu();w=time.monotonic()
 out=coupled(d,1,json.load(gzip.open(HERE/'prices.json.gz')),gzip.open(HERE/'survived.gz').readlines())
 P=unpack(out)
 h=[min(len(P[j]),len(P[j+1]))for j in range(0,256,2)]
 print('cross',len(P),sum(map(len,P)),sum(h),min(h),max(h),'CPU',cpu()-t)
 f=HERE/'coupled.gz'
 if '--record'in sys.argv:f.write_bytes(gzip.compress(out,mtime=0))
 else:assert gzip.decompress(f.read_bytes())==out
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))

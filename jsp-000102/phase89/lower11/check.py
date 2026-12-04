"""Compare independent literal placements and verify quotient witnesses."""
from low import *
def cc(d):
 src=(d/'v.cpp').read_text().replace('++N;', 'cout<<0<<" "; for(int e:w)cout<<e<<" ";cout<<"\\n";++N;')
 pos=src.index('  if(!signatures.insert')
 end=src.index('\n }',pos)
 src=src[:pos]+'''  cout<<1<<" "<<signatures.insert(string((char*)C.data(),114)).second<<" "<<m<<" ";
  for(int i=0;i<8;i++)cout<<mv[1<<i]<<" ";for(int e:w)cout<<e<<" ";for(int f:C)cout<<f<<" ";cout<<"\\n";'''+src[end:]
 for key,body in [('ind', (T/'check.cpp').read_text()),('ext',src)]:
    sp.run(['g++','-O3','-march=native','-std=c++20','-I',str(T),'-x','c++','-','-o',d/key],input=body.encode(),check=True)
def transform(w,shift,pi):
 for e in w:
    x,j=divmod(e,8);x^=shift
    y=sum(pi[k]for k in range(8)if x>>k&1)
    yield 8*(y&~pi[j])+pi[j].bit_length()-1
def parity(w):
 s=set()
 for e in w:
    x,j=divmod(e,8)
    for k in range(8):
       if j==k:continue
       f=256*(x&~(1<<k))+(1<<j)+(1<<k)
       s.symmetric_difference_update([f])
 return tuple(sorted(s))
def test(d,n,a):
 m=14-n;b=46-a
 raw=bank(d,m,b).read_bytes()
 assert json.load(gzip.open(T/f'm{n}a{a}.gz'))['checked'][0][0]==[m,b,raw.count(b'\n'),sha(raw)]
 rows=raw.splitlines(True)
 count=min(len(rows),65 if n==3 else 17)
 sel=[rows[(2*k+1)*len(rows)//(2*count)]for k in range(count)]
 pi=(32,2,16,1,64,4,8,128)
 scrambled=[' '.join(map(str,transform(reversed(list(map(int,line.split()))),93,pi)))+'\n'for line in sel]
 counts=[]
 for t,buf in enumerate((b''.join(sel),''.join(scrambled).encode())):
    args=['1',str(m),str(a)]
    X=sp.check_output([d/'ind',*args],input=buf)
    expected=sorted(tuple(sorted(map(int,s.split())))for s in X.splitlines())
    if not t:other=sorted(tuple(sorted(transform(w,93,pi))) for w in expected)
    else:assert expected==other
    Y=sp.check_output([d/'ext',*args],input=buf,stderr=sp.DEVNULL)
    literal=[];images=set();pre=0;real=[]
    for row in Y.splitlines():
       k,*v=map(int,row.split())
       if k==0:literal.append(tuple(sorted(v)));continue
       take,s=v[:2];perm=v[2:10];w=v[10:25];key=tuple(v[25:])
       assert sorted(perm)==[1<<i for i in range(8)]and 0<=s<256
       assert len(key)==57 and parity(transform(w,s,perm))==key
       assert take==int(key not in images)
       images.add(key);pre+=1
       if take:real.append(w)
    assert sorted(literal)==expected and len(set(expected))==len(expected)
    out=sp.check_output([d/'go',*args],input=buf,stderr=sp.DEVNULL)
    assert [list(map(int,s.split()))for s in out.splitlines()]==real
    counts.append([len(expected),pre,len(real),sha(X),sha(Y),sha(out)])
 print(n,a,count,[u[:3]for u in counts],flush=True)
 return [n,a,count,counts]
def main(d):
 tic=cpu()
 if '--reuse' not in sys.argv:single.make(d)
 cc(d)
 x=[test(d,n,a)for n in (3,4)for a in targets(n)]
 f=T/'check.json'
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=x,cpu=cpu()-tic),indent=1)+'\n')
 else:assert json.loads(f.read_text())['checked']==x
 print('CPU',cpu()-tic,flush=True)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as tmp:
    main(Path(sys.argv[sys.argv.index('--dir')+1]if '--dir'in sys.argv else tmp))

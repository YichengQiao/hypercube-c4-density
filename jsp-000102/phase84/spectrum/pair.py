"""At 99 normalize the four-hole prism. At 100 normalize the nine-hole prism."""
from prism import *
import five,struct
def build(d):
    txt=(five.here/'five.cpp').read_text().replace('h>=5&&h<=8','h==4||h==9')
    (d/'five.cpp').write_text(txt);five.here=d;five.build(d)
def mark(r,j):
    """Move axis j to the last position, shifting subsequent axes down."""
    def perm(v):return v%(1<<j) + ((v>>(j+1))<<j) + ((v>>j&1)<<5)
    a=[0]*6
    for i,w in enumerate(r):
        k=5 if i==j else i-(i>j)
        while w:
            b=w&-w;w^=b;x=b.bit_length()-1
            x=perm(x+((x>>i)<<i))
            assert not x>>k&1
            a[k]|=1<<((x%(1<<k))+((x>>(k+1))<<k))
    assert a[-1].bit_count()==23
    return a
def files(d,t,k):
    target=spec(k)[1:];a=lower(t);massinfo=mass(t,k)
    allow={tuple(sorted([*v,23])) for v in massinfo}
    high=[r[:6]for r in data(t)if tuple(sorted(x.bit_count()for x in r[:6])) in allow]
    fn=d/f'{t}bank';assert cores.seal(fn)==json.loads((here/(fn.name+'.json')).read_bytes())['checked']['sha']
    if t==100:
        other=[r[:6]for r in struct.iter_unpack('<7I',fn.read_bytes())]
        fn=d/('high'+str(k));q=sorted(massinfo);a=[]
        for r in high:
            for j,u in enumerate(r):
                if u.bit_count()==23:a.append(mark(r,j))
        fn.write_bytes(b''.join(struct.pack('<7I',*v,0)for v in a))
        high=other;m=28
    else:q=[a];m=23
    init=''.join(' '.join(map(str,x))+'\n'for x in [target,[len(q)],*q,[len(high)],*high]).encode()
    return fn,m,init
def run(d,t,k,period=1):
    s=cores.cpu();w=time.monotonic();fn,m,a=files(d,t,k)
    path=d/f'n{t}-{k}-{period}'
    with path.open('wb')as f:
        z=sp.run([d/'solve',fn,str(period),str(m)],input=a,stdout=f,stderr=sp.PIPE,check=True)
    counts=list(map(int,z.stderr.split()));print(counts)
    assert path.stat().st_size==56*sum(counts[6:])
    a=dict(checked=dict(counts=counts,sha=cores.seal(path)),cpu_s=cores.cpu()-s,wall_s=time.monotonic()-w,peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(a)
    ref=here/(path.name+'.json')
    if '--record'in sys.argv:ref.write_text(json.dumps(a,indent=2)+'\n')
    else:assert a['checked']==json.loads(ref.read_text())['checked']
if __name__=='__main__':
    d=Path(sys.argv[1])
    if sys.argv[2]=='prep':build(d)
    else:run(d,*map(int,sys.argv[2:5]))

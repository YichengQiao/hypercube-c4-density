"""The 104+104 case. Estimate the new 25-marked prism census."""
from hard import *
import math
def qs():
    low=json.load(gzip.open(root/'phase73/min37/prisms.json.gz'))['low']
    assert len(low)==421 and all(r[5].bit_count()==26 for r in low)
    p=set(tuple(sorted(y.bit_count()for y in r[:5])) for r in low)
    return sorted({z for q in p for x in it.permutations(q)
       if (z:=tuple(sorted(u-y for u,y in zip(target,x))))[-1]<=23})
def run(d,period,export):
    s=cores.cpu();w=time.monotonic()
    src=source(102,export).replace('102','104').replace('popcount(h)==6','popcount(h)==7').replace('k=63','k=127').replace('906192',str(math.comb(32,7)))
    src=src.replace('long leaves=', 'int balanced; long leaves=')
    src=src.replace('sort(a.begin(),a.end());', '''
 for(int i=0;i<5;i++)if(a[i]<22&&!(balanced>>i&1))return 0;
 sort(a.begin(),a.end());''')
    src=src.replace('auto last=graphs;dfs(w,Word{},mass);', '''auto last=graphs;balanced=0;
  for(int d=0;d<5;d++){
     int count=0;for(U k=h;k;k&=k-1)count+=(countr_zero(k)>>d)&1;
     if(count==3||count==4)balanced|=1<<d;
  }
  if(popcount((unsigned)balanced)>=3 && n%'''+str(period)+'''==0)dfs(w,Word{},mass);''')
    sp.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',d/'last'],input=src.encode(),check=True)
    q=qs();dat=''.join(' '.join(map(str,z))+'\n' for z in q).encode()
    name=('bank' if export else 'survey')+str(period)
    with (d/name).open('wb') as f:r=sp.run([d/'last'],input=dat,check=True,stdout=f,stderr=sp.PIPE)
    ck=dict(src=hashlib.sha256(src.encode()).hexdigest(),sha=cores.seal(d/name),rows=[list(map(int,x.split()))for x in r.stderr.splitlines()])
    z=dict(checked=ck,cpu_s=cores.cpu()-s,wall_s=time.monotonic()-w,peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(z)
    ref=here/(name+'.json')
    if '--record'in sys.argv:ref.write_text(json.dumps(z,indent=2)+'\n')
    else:assert ck==json.loads(ref.read_text())['checked']
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]),'--bank'in sys.argv)

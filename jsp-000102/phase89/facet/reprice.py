"""Extra prices on the companion of a deficit-one anchor."""
from anchor import *
def keys0():
 return [r[0] for p in sorted(HERE.glob('hash8-*.gz'))for r in json.load(gzip.open(p))['checked']['rows']if not r[1]]
def keys(d):
 selected,book,start=setup(d)
 R=[tuple(map(int,s.split()))for s in json.load(gzip.open(HERE/'prices8.gz'))['roots'].splitlines()]
 Z=defaultdict(int);usage=[]
 for j in keys0():
    rs,l,h,opts=selected[j]
    f,b,_=rs[0]
    for p,W in opts:
       for a,c,x,y in W:
          if max(gap(a),gap(c))!=2:continue
          g=int(gap(c)==2)
          r=R[20*f+4*p+2*b+g]
          q=(a,c)[g]
          z=tuple(q[r[5:10].index(t)]for t in range(5))
          m=h-(x if g else y)
          key=r[:5]+z
          Z[key]=max(Z[key],m)
          usage.append([j,p,1-g,book.index((a,c)[1-g]),key])
 return Z,usage
def run(d):
 t=local.cpu()
 Z,usage=keys(d)
 inp='\n'.join(' '.join(map(str,(*k,v)))for k,v in sorted(Z.items())).encode()
 s=prep.focus.source().decode().split('int main(int ac,char**av)')[0]
 c=(local.D/'price.cpp').read_text().replace('int best=0;', 'int best=max(0,31-m);m=32;')
 src=(s+c).encode()
 prep.old.compile(d,src)
 z=sp.run([d/'scan','2'],input=inp,capture_output=True,check=True)
 m={}
 for line in z.stdout.splitlines():
    u=tuple(map(int,line.split()))
    m[u[:10]]=32-u[10]
 rows=[[j,p,b,n,m[key]] for j,p,b,n,key in usage]
 check=dict(input=hash(inp),src=hash(src),out=hash(z.stdout),rows=rows)
 file=HERE/'reprice8.gz';cpu=local.cpu()-t
 print(len(Z),len(rows),cpu)
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=cpu)).encode(),mtime=0))
 else:assert json.load(gzip.open(file))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(Path(d))

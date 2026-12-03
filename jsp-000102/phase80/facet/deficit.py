"""One chamber deficient, for a specified spectrum next to 38 and 39."""
from generate import *
import far
def small(d):
 t=cpu();w=time.monotonic()
 for v,x in [('single','sg'),('defect','dg')]:
    subprocess.run(['g++','-std=c++20','-O3','-march=native',str(D/(v+'.cpp')),'-o',str(d/x)],check=True)
 with (d/'data').open('rb')as f,(d/'single').open('wb')as g:
    z=subprocess.run([d/'sg',d/'data'],stdin=f,stdout=g,stderr=subprocess.PIPE,check=True)
 assert (d/'single').stat().st_size==8594*10
 save('deficient',dict(text=z.stderr.decode().strip(),sha=sha(d/'single')),t,w)
def quotas():
 a=json.load(gzip.open(J/'phase64/census/atlas132.json.gz'))['graphs']
 v={tuple(sorted(w.bit_count()for w in t[:6]))for t in a}
 x={tuple(sorted(85-i-j for i,j in zip(b,c)))for b in v for r in v for c in set(itertools.permutations(r))}
 q=sorted([list(t[2:])+[38,39] for t in x if t[:2]==(38,39)])
 assert len(q)==6
 return q
def go(d,i):
 t=cpu();w=time.monotonic();key=f'def{i}'
 f=d/'single';assert sha(f)==json.loads((D/'deficient.json').read_text())['checked']['sha']
 quota=quotas()[i];out=d/('near'+str(10+i))
 with (d/'data').open('rb')as h:
    z=subprocess.run([d/'dg',f,'1',str(i),out],stdin=h,check=True,stderr=subprocess.PIPE,timeout=int(far.os.environ.get('CAP_SECONDS',360)))
 text=z.stderr.decode().strip();print(text,cpu()-t)
 save(key,dict(q=quota,text=text,sha=sha(out)),t,w)
if __name__=='__main__':
 d=Path(sys.argv[1])
 if sys.argv[2]=='prep':small(d)
 else:go(d,int(sys.argv[2]))


"""One-edge exchange components in their original frames."""
from base import *
import sweep,fast
from math import comb
def source():
 s=fast.src().decode()
 a=s.index('  for(auto N:small)')
 b=s.index('             short score=',a)
 code=(ROOT/'phase87/q3/fast.inc').read_text()
 s='#include <immintrin.h>\n'+s[:a]+code+'\n'+s[b:]
 z=' int used=0;'
 y='Graph ground=graph(ops[k].apply(N)),images[32];'
 assert s.count(z)==s.count(y)==1
 s=s.replace(z,''' static __m256i image[24][5][2][256];
 for(int k=0;k<24;k++)for(int i=0;i<5;i++)for(int p=0;p<2;p++)
 for(int w=0;w<256;w++){
   G g{};g[i]=w<<(p*8);
   Graph u=graph(ops[32*k].apply(g));
   image[k][i][p][w]=_mm256_loadu_si256((__m256i*)u.data());
 }
 '''+z)
 s=s.replace(y,'''Graph ground,images[32];__m256i u=_mm256_setzero_si256();
      for(int b=0;b<5;b++)u|=image[k/32][b][0][N[b]&255]|image[k/32][b][1][N[b]>>8];
      _mm256_storeu_si256((__m256i*)ground.data(),u);''')
 return s.encode()
def getp(d):
 m,b,cs,L=data(d,4,json.load(gzip.open(HERE4/'prices.json.gz')))
 P=[]
 for i,line in enumerate(gzip.open(HERE4/'survived.gz')):
    k,*u=map(int,line.split())
    assert i==k
    P.append({j:m[j][6][2:] for j in u})
 return m,b,cs,L,P,physical()
def plans(p):
 m,_,_,_,_,F=p
 out={}
 for ids in clusters(F):
    _,rows=engine.prepare_input(p,ids)
    c=Counter((max(m[j][5]),43-sum(u[6:10]))for j,u in rows.items())
    cost=[sum(comb(t+4,4)*n for (g,t),n in c.items()if g==i)for i in (1,2)]
    out[str(ids[0])]=dict(ids=ids,arrays=len(rows),cost=cost,slack=max(t for g,t in c))
 return dict(sorted(out.items(),key=lambda p:sum(p[1]['cost'])+p[1]['cost'][1]))
def main(d):
 t=cpu()
 z=plans(getp(d))
 assert sorted(i for x in z.values()for i in x['ids'])==list(range(184))
 path=HERE4/'plans.json'
 if '--record'in sys.argv:path.write_text(json.dumps(z,indent=1)+'\n')
 else:assert json.loads(path.read_text())==z
 print('groups',len(z),sum(v['arrays']for v in z.values()),sum(sum(v['cost'])for v in z.values()),list(z.items())[:4],list(z.items())[-4:],cpu()-t)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))

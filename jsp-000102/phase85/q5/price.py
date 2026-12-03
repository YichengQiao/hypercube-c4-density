from ledger import *
import local
def compile(d):local.build(d,'price')

def run(d,g,limit=[]):
 cap,L,book,eligible=build(d,True)
 rows=[tuple(map(int,s.split()))for s in (d/'c0').read_text().splitlines()[:308]]
 q={v for u in eligible for v in u[:4]if 68-2*v[-1]-sum(v[:4])==g}
 ask=set()
 for r in rows:
    f=r[:5];p=r[5:10];s=tuple(t.bit_count()for t in f)
    for y in q:
        x=tuple(y[p.index(i)]for i in range(5))
        ask.add((*f,*x,cap(x,s)))
 payload=''.join(' '.join(map(str,r))+'\n'for r in sorted(ask)).encode()
 with open(d/f'p{g}','wb')as f:sp.run([d/'price',str(g),*limit],input=payload,stdout=f,check=True)
if __name__=='__main__':
 d=Path(sys.argv[1])
 if sys.argv[2]=='prep':compile(d)
 else:run(d,int(sys.argv[2]),sys.argv[3:])

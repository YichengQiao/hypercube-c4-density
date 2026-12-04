"""Generate physical two-site cover witnesses. Generating a relation implies no decision alone."""
from price2 import *
from run2 import groups
from itertools import permutations
from functools import lru_cache
def rows(k):
 R=groups.radius
 E=groups.E
 v=gzip.decompress((E/f'pairs{k}.gz').read_bytes())
 s=gzip.decompress((E/f'sets{k}.gz').read_bytes())
 for line in s.splitlines():
    i,n,j,alpha,b,c,h,*joins=map(int,line.split())
    if b+c>8:continue
    a=int.from_bytes(v[48*i:48*i+24],'little')
    z=int.from_bytes(v[48*i+24:48*i+48],'little')
    w=R.pivot(a,z,b,c)
    for m in joins:
       r=w if (m^w).bit_count()<32 else R.MASK^w
       d=(m^r).bit_count()+2*bool(b+c)
       if d>4:continue
       is_product=d==2 and r.bit_count()==39 and b+c==0
       if is_product:continue
       yield i,m,d,groups.pack(a,z,m)
def go(d,k,record=False):
 t=cpu()
 bases=products(k)
 X=list(rows(k))
 def words(u):return [(u>>(64*i))%(1<<64)for i in range(7)]
 raw=[f'{k} {len(X)} {len(bases)}']
 raw+=[' '.join(map(str,words(z)))for z in [v[-1]for v in X]+bases]
 f=P/f'links{k}.gz'
 q=subprocess.check_output([d/'transfer'],input=('\n'.join(raw)+'\n').encode())
 print('relation',k,len(X),q.count(b'\n'),cpu()-t,flush=True)
 if record:
    assert not f.exists()
    f.write_bytes(gzip.compress(q,mtime=0))
 else:assert q==gzip.decompress(f.read_bytes())
 status=set()
 counts=Counter();B=[w.bit_count()for w in words(X[0][-1])]
 perms=[p for p in permutations(range(7))if all(B[p[i]]==B[i]for i in range(7))]
 def edge(v,i):return 1<<(64*i+v%(1<<i)+(v>>(i+1)<<i))
 @lru_cache(None)
 def star(v):return sum(edge(v,i)for i in range(7))
 @lru_cache(None)
 def mapped(b,m,t):
    p=perms[m]
    z=0
    for v in range(128):
       y=t^sum(((v>>i)&1)<<p[i]for i in range(7))
       for j in range(7):
          if not (v>>j)&1 and edge(v,j)&bases[b]:
             z|=edge(y,p[j])
    return z
 for r in q.splitlines():
    b,a,m,t0,u,v=map(int,r.split())
    x=X[a]
    assert mapped(b,m,t0)&~(x[3]|star(u)|star(v))==0
    if a not in status:
       status.add(a);counts[x[2]]+=1
 print('additional at each radius',sorted(counts.items()),'CPU',cpu()-t)
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as tmp:
    d=Path(tmp)
    subprocess.run(['g++','-march=native','-O3','-std=c++20',P/'transfer.cpp','-o',d/'transfer'],check=True)
    for k in (2,7):go(d,k,'--record'in sys.argv)

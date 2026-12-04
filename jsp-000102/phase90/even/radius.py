"""Repair both 132 sheets; compute the exact distance of each completion to odd."""
from pathlib import Path
import sys,struct,time,collections,itertools,gzip,hashlib,json,functools
P=Path(__file__).resolve().parent
MASK=(1<<64)-1
def edge(j,t):return j*32+(t&((1<<j)-1))+(t>>(j+1)<<j)
F=[sum(1<<edge(j,t) for j,t in [(a,x),(a,x|(1<<b)),(b,x),(b,x|(1<<a))])
   for a,b in itertools.combinations(range(6),2)
   for x in range(64)if x & (1<<a | 1<<b)==0]
assert len(F)==240 and len(set(F))==240
B=[sum(1<<i for i,f in enumerate(F)if f>>j&1) for j in range(192)]
repair={B[i]^B[j]:1<<i | 1<<j for i in range(192)for j in range(i)}
assert len(repair)==192*191//2
@functools.lru_cache(None)
def two(r):
 s=sum(1<<i for i,f in enumerate(F)if (r&f).bit_count()%2==0)
 assert s.bit_count()==8
 return repair[s]
# An independent verification of the cut bound used in the text via recursion.
E=[0,0]
for d in range(1,7):
 m=2**(d-1)
 E=[max(E[j]+E[i-j]+min(j,i-j)for j in range(max(0,i-m),min(m,i)+1))for i in range(2*m+1)]
assert min(5*i-2*E[i]for i in range(1,32))==5 and 6*32-2*E[32]==32
def pivot(a,z,b,c):
 if b:a^=two(a)
 if c:z^=two(z)
 w=0
 # Successively extend to the next coordinate on the prefix subcube.
 for l in range(6):
    base=1<<l
    mate=((~(a^z)>>(32*l))&((1<<base)-1))^w
    w|=mate<<base
 return w
def run(k):
 t=time.process_time()
 v=gzip.decompress((P/f'pairs{k}.gz').read_bytes())
 s=gzip.decompress((P/f'sets{k}.gz').read_bytes())
 for f,raw in [(f'reverse{k}.json',v),(f'sets{k}.json',s)]:
    assert json.loads((P/f).read_text())['checked']['sha']==hashlib.sha256(raw).hexdigest()
 h=collections.Counter()
 cluster=collections.Counter()
 for r in s.splitlines():
    i,n,j,alpha,b,c,_,*joins=map(int,r.split())
    if b+c>8:continue
    a=int.from_bytes(v[48*i:48*i+24],'little')
    z=int.from_bytes(v[48*i+24:48*i+48],'little')
    w=pivot(a,z,b,c)
    for word in joins:
       d=(w^word).bit_count()
       d=min(d,64-d)+2*bool(b+c)
       assert d<=30 or not(b+c)
       h[(alpha,b+c,d)]+=1
    cluster[(alpha,b+c,max(w.bit_count(),64-w.bit_count()))]+=1
 tab=lambda c: sorted([*x,y]for x,y in c.items())
 checked=dict(radius=tab(h),odd_joins=tab(cluster))
 print(checked)
 f=P/f'radius{k}.json'
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=checked,cpu=time.process_time()-t),indent=2)+'\n')
 else:assert checked==json.loads(f.read_text())['checked']
if __name__=='__main__':
 if not __debug__:raise ValueError
 run(int(sys.argv[1]))

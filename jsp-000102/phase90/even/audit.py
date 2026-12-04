"""Physical validation of the complete input and short odd repairs."""
from radius import *
@functools.lru_cache(None)
def measure(a):
 assert a.bit_count()==132
 y=[(a&f).bit_count()for f in F];assert max(y)<=3
 n=sum(x%2==0 for x in y)
 if n!=8:return n,a
 t=two(a)
 assert all(((a^t)&f).bit_count()%2 for f in F)
 assert (t.bit_length()-1)//32==((t&-t).bit_length()-1)//32
 return n,a^t
@functools.lru_cache(2**16)
def place(v,d):
 w=1<<d
 return sum((v>>(w*i)&((1<<w)-1))<<(2*w*i)for i in range(32//w))
def audit(k):
 v=gzip.decompress((P/f'pairs{k}.gz').read_bytes())
 s=gzip.decompress((P/f'sets{k}.gz').read_bytes())
 for f,raw in [(f'reverse{k}.json',v),(f'sets{k}.json',s)]:
    assert json.loads((P/f).read_text())['checked']['sha']==hashlib.sha256(raw).hexdigest()
 h=collections.Counter();types=h.copy();exceptions={};sizes=h.copy()
 bases=collections.defaultdict(set)
 products=collections.defaultdict(set)
 q={7:(47,45,43,43,43,43),2:(47,45,45,43,43,41)}[k]
 for r in s.splitlines():
    i,n,j,alpha,b,c,_,*joins=map(int,r.split())
    a=int.from_bytes(v[48*i:48*i+24],'little')
    z=int.from_bytes(v[48*i+24:48*i+48],'little')
    s0,x=measure(a);s1,y=measure(z)
    assert (s0,s1)==(b,c)
    common=[]
    if b+c<=8:w=pivot(a,z,b,c)
    for d in range(6):
       rr,ss=[t>>(d*32)&0xffffffff for t in (a,z)]
       assert rr.bit_count()+ss.bit_count()==q[d]
       common.append(place(rr&ss,d))
       if b+c<=8:
          der=place((x^y)>>(32*d)&0xffffffff,d)
          mask=place(0xffffffff,d)
          assert (w^(w>>(1<<d)))&mask == (der^mask)
    for J in joins:
       assert J.bit_count()==37 and all(not(J & (J>>(1<<d)) & common[d])for d in range(6))
       if b+c<=8:
          w0=w if (w^J).bit_count()<32 else w^MASK
          distance=(x^a).bit_count()+(y^z).bit_count()+(w0^J).bit_count()
          h[alpha,b+c,distance]+=1
          if distance<8:
             key=distance,x.bit_count()+y.bit_count()+w0.bit_count()
             sizes[key]+=1;bases[key].add((x,y,w0))
             if key==(2,303):
                assert x==a and y==z and w0.bit_count()==39 and w0&J==J
                products[x,y,w0].add(J)
       if b+c>8 or distance>=8:
          f=sum(((a>>(32*d)&0xffffffff)|((z>>(32*d)&0xffffffff)<<32))<<(64*d)for d in range(6))
          exceptions[f|(J<<384)]=(i,b,c)
       types[alpha,b,c]+=1
 tab=lambda c: sorted([*x,y] for x,y in c.items())
 assert tab(types)==json.loads((P/f'sets{k}.json').read_text())['checked']['types']
 assert tab(h)==json.loads((P/f'radius{k}.json').read_text())['checked']['radius']
 for kind in ('rare','high'):
    for i,b,c,f in json.load(gzip.open(P/f'{kind}{k}.gz'))['checked']['labels']:
       assert exceptions.pop(f)==(i,b,c)
 assert not exceptions
 assert len(products)=={7:32,2:60}[k] and all(len(v)==741 for v in products.values())
 result=dict(sizes=tab(sizes),bases=tab({k:len(v)for k,v in bases.items()}))
 print(result)
 return result
if __name__=='__main__':
 if not __debug__:raise ValueError
 t=time.process_time();x={str(k):audit(k)for k in (7,2)}
 f=P/'audit.json'
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=x,cpu=time.process_time()-t),indent=2)+'\n')
 else:assert x==json.loads(f.read_text())['checked']

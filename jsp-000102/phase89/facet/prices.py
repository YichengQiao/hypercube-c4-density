from grid import *
def physical(k):
    F=prep.words(k)[::2]
    assert len(F)=={9:91,8:161}[k]
    assert all(tuple((g>>(64*i)&(2**64-1)).bit_count()for i in range(7))==
        (47,*(85-x for x in quota[k]),37)for g in F)
    return F
def slot(x,k):return x%(1<<k)+(x>>(k+1))*(1<<k)
def chamber(g,k,b,c):
    cols=[x for x in range(1,7)if x!=k+1]
    out=[0]*5
    for x in range(32):
       t=sum((x>>i&1)<<p for i,p in enumerate(cols)) + b + (c<<(k+1))
       for i,p in enumerate(cols):
           if not x>>i&1:out[i]|=(g>>(64*p+slot(t,p))&1)<<slot(x,i)
    return tuple(out)
def read(k):
    return [chamber(g,i,b,c)
      for g in physical(k) for i,b,c in product(range(5),range(2),range(2))]
def setup(d,k,top):
    book,cap,up,vals,proj,planes=shape(k,d)
    local.build(d,'local')
    raw=prep.call(d,read(k),['local',0])
    R=[tuple(map(int,s.split()))for s in raw.splitlines()]
    unique=[set(r[:10]for j,r in enumerate(R) if j//4%5==i)for i in range(5)]
    print('roots',len(set(r[:5]for r in R)),flush=True)
    requests=[set()for _ in range(3)]
    for i in range(5):
       want=set()
       for row in vals:
          for a in row:
             if 72+2*(32-a[5])-sum(a[:5])+a[i]>2:continue
             for x,y in proj(a,i):
                if gap(x)>top or not 12<=x[4]<=14:continue
                want.add(x)
       for r in unique[i]:
          f,p=r[:5],r[5:]
          fq=tuple(v.bit_count()for v in f)
          for x in want:
             y=tuple(x[p.index(j)]for j in range(5))
             requests[gap(x)].add((*f,*y,cap(y,fq)))
    print('asks',[len(s)for s in requests],flush=True)
    return raw,requests
def run(k,d):
 t=local.cpu()
 raw,ask=setup(d,k,2 if '--full'in sys.argv else 1)
 local.build(d,'price')
 out=[]
 for i,v in enumerate(ask):
    if not v:continue
    out.append(prep.call(d,sorted(v),['price',i]))
 f=HERE/f'prices{k}.gz'
 z=dict(roots=raw,prices=''.join(out))
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0))
 else:assert json.load(gzip.open(f))==z
 print(local.cpu()-t)
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))

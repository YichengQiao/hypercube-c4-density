"""Read physical sparse terminal exceptions and check literal triple packings."""
from build import *
sys.path.insert(0,str(D.parent/'low'))
from retry import physical,solve
def tickets(k,d):
    nr,fa=d/f'v{k}-215.txt',d/f'b{k}'
    ck=lambda key:json.loads((D/(key+'.json')).read_text())['checked']
    ids=ck(f't{k}')['miss']
    if not ids:return []
    assert stamp(nr)==ck(f'v{k}-215')['output'] and stamp(fa)==ck(f'b{k}')['output']
    ni,pi=map(set,zip(*ids));rows={}
    with nr.open()as f:
        for i,z in enumerate(f):
            if i in ni:rows[i]=list(map(int,z.split()))
    words=[];ps={};idx=0
    with fa.open('rb')as f:
        *q,n=struct.unpack('<7I',f.read(28))
        for i in range(n):
            *g,r=struct.unpack('<7I',f.read(28))
            words.append(g)
            for b, in struct.iter_unpack('<I',f.read(4*r)):
               if idx in pi:ps[idx]=(i,b)
               idx+=1
        assert not f.read(1)
    def convert(g):
        return [sum(1<<(x&31)for x in range(64)if x.bit_count()%2 and m>>((x^(1<<i))>>1)&1)for i,m in enumerate(g)]
    result=[]
    for r,idx in ids:
        row=rows[r]
        assert row[13:]==q
        h=sum(1<<((x&31)+(32 if not x.bit_count()%2 else 0))for x in range(64)if not(row[0]>>x&1))
        a,b=ps[idx]
        pair=[h]+convert(words[a])+convert(words[b])
        ans=solve(row,pair)
        result.append([r,row,pair,ans])
    return result
def verify(r):
    i,row,pair,t=r
    a,b,c,W=t
    def endpoints(p):
        s=set(x for e in p for x in e)
        assert len(s)==2*len(p)
        return s
    assert len(set(W))==len(W) and len(a)+len(b)+len(c)+len(W)>70
    assert set(W).isdisjoint(endpoints(a)|endpoints(b)|endpoints(c))
    assert all(0<=x<64 and not row[0]>>x&1 for x in W)
    u,v=[physical(pair[i:i+6],True)for i in (1,7)]
    for m,s in [(a,u&physical(row[1:7])),(b,v&physical(row[7:13])),(c,u&v)]:assert set(map(tuple,m))<=s
def main(o):
    t=cpu();data=[];left=[]
    for k in map(int,o.groups):
       rows=tickets(k,o.work)
       for r in rows:
          if r[-1]is None:left.append([k,r[0]])
          else:verify(r)
       data+=rows
    blob=json.dumps(data,separators=(',',':')).encode()
    name=D/'tickets.json.gz'
    if o.record:
        assert o.groups=='012345678'
        name.write_bytes(gzip.compress(blob,mtime=0))
    if name.exists()and o.groups=='012345678':assert gzip.decompress(name.read_bytes())==blob
    print(len(data),len(left),left[:35],cpu()-t)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('work',type=Path)
    p.add_argument('--groups',default='012345678')
    p.add_argument('--record',action='store_true');main(p.parse_args())


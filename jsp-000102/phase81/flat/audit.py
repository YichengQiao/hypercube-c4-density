"""Check actual squares, split counts and the complete ordered input to the solver."""
import itertools,json,time,hashlib,sys
from pathlib import Path
from geo import D,rows
def sha(s):return hashlib.sha256(s).hexdigest()
def main(t):
    st=time.process_time()
    edge=set()
    for x in range(256):
        for i in range(8):
            if not x>>i&1:edge.add(8*x+i)
    # Opposite corners determine an unordered square. Require the smaller
    # corner to be zero in both variable bits to avoid repeats.
    links=[0]*2048;c=[0]*8;l=[0]*8;j=0
    for x in range(256):
        for y in range(x+1,256):
            b=x^y
            if b.bit_count()!=2 or b&x:continue
            v=1<<j;j+=1
            for i in range(8):
                if b>>i&1:
                    c[i]|=v
                    links[8*x+i]|=v
                    links[8*(y^(1<<i))+i]|=v
                elif not x>>i&1:l[i]|=v
    assert j==1792 and len(edge)==1024 and all(links[q].bit_count()==7 for q in edge)
    stats=json.loads((D/'geo.json').read_bytes())['data']
    W=set()
    for a,b,m,n in rows():
        k=f'w{m}_{a}'
        buf=(t/k).read_bytes()
        assert [len(buf.splitlines()),sha(buf)]==stats[k][:2]
        for row in buf.splitlines():
            es=list(map(int,row.split()))
            assert len(es)==15 and len(set(es))==15 and set(es)<=edge
            q=used=0
            for e in es:q^=links[e];used|=1<<(e%8)
            h=[(u&q).bit_count()for u in c]
            assert min(h)==7 and q.bit_count()==53
            assert any(h[i]==7 and not used>>i&1 and
                 ((l[i]&q).bit_count(),sum(not e>>(i+3)&1 for e in es))in ((a,m),(b,n))for i in range(8))
            W.add(row)
    W=sorted(W)
    print('Diagonals checked',len(W),time.process_time()-st,flush=True)
    receipts=json.loads((D/'field.json').read_bytes())['rows']
    assert [r['start']for r in receipts]==list(range(0,len(W),5000))
    for r in receipts:
        data=W[r['start']:r['start']+5000]
        assert len(data)==r['words'] and sha(b'\n'.join(data)+b'\n')==r['hashes'][0]
        assert [(u[0],len(u)-1)for u in r['tail']]==[(i,k)for i,k,_ in r.get('deep',[])]
    print('Complete terminal index',len(receipts),time.process_time()-st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    main(Path(sys.argv[1]))

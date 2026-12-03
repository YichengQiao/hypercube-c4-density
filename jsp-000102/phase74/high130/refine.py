"""Construct the three ordinary matchings together with their overlapping site charge."""
from tickets import *
from retry import match
def find(row,pair):
    H={x for x in range(64)if not row[0]>>x&1}
    f=physical(pair[1:7],True);g=physical(pair[7:13],True)
    sheets=[physical(row[1:7])&f,physical(row[7:13])&g,f&g]
    def price(W):
        a=[match({e for e in s if e[0]not in W and e[1]not in W},None) for s in sheets]+[sorted(W)]
        return sum(map(len,a)),a
    for h in range(32):
        W=set();m=price(W)[0]
        for j in range(64):
           k=(h*11+j*(2*h+1))%64
           i=(k&31)|((1^(k.bit_count()&1))<<5)
           if i not in H:continue
           n,a=price(W|{i})
           if n>70:return a
           if n>m or n==m and h>=8:m=n;W.add(i)
    return None
def run(record):
    t=cpu();v=json.load(gzip.open(D/'tickets.json.gz'));add={}
    for i,r in enumerate(v):
        if r[-1]is not None:continue
        h=find(r[1],r[2]);print(i,r[0],h is not None,flush=True)
        if h:verify(r[:3]+[h]);add[i]=h
    blob=json.dumps(add,separators=(',',':')).encode()
    path=D/'refine.json.gz'
    if record:path.write_bytes(gzip.compress(blob,mtime=0))
    if path.exists():assert gzip.decompress(path.read_bytes())==blob
    print(len(add),cpu()-t)
if __name__=='__main__':run('--record'in sys.argv)


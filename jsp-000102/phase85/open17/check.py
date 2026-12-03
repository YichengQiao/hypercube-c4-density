"""Physically verify open patterns and compare the longer ones to radius."""
from census import *
from collections import Counter
import subprocess
sys.path.insert(0,str(HERE.parents[1]/'phase83'))
from audit83 import build
def work(t):
    start=cpu();inc,side,axes=build()
    R=json.load(gzip.open(HERE.parent/'radius/geometry.json.gz'))['words']
    out=[]
    for i in (5,7):
        b=gzip.decompress((t/f'{i}.gz').read_bytes())
        assert hashlib.sha256(b).hexdigest()==json.loads((HERE/f'{i}.json').read_text())['checked']['sha']
        W=json.loads(b)['words'];del b
        lens=Counter()
        for j,w in W:
            assert j==i and len(w)==len(set(w))
            z=0
            for e in w:z^=inc[e]
            assert z.bit_count()==57 and min((z&a).bit_count()for a in axes)==j
            lens[len(w)]+=1
        old=[(k,w)for k,(q,w)in enumerate(R) if q==i]
        new=[(k,w)for k,(_,w)in enumerate(W)if len(w)!=17]
        raw=''.join(f'{i} {len(w)} '+' '.join(map(str,w))+'\n'for k,w in old+new)
        keys=list(map(int,subprocess.check_output([t/'key'],text=True,input=raw).split()))
        n=len(old)
        assert keys[:n]==list(range(n)) and sorted(keys[n:])==list(range(n))
        out.append(dict(v=i,short=lens[17],pairs=[[k,old[a][0]]for (k,_),a in zip(new,keys[n:],strict=True)]))
        print(i,lens,len(new),flush=True)
    file=HERE/'identified.gz'
    if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=out,cpu=cpu()-start)).encode(),mtime=0))
    else:assert json.load(gzip.open(file))['checked']==out
if __name__=='__main__':
    if not __debug__:raise ValueError
    work(Path(sys.argv[1]).resolve())

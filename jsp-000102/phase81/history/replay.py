"""Density check of the full physical catalogues at minima one and three."""
import tempfile,sys,json,gzip,hashlib,itertools
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'flat'))
import solve
def inputrows(t,record):
    links=[0]*2048; axes=[0]*8
    idx=0
    for a,b in itertools.combinations(range(8),2):
        for x in range(256):
            if x&(1<<a|1<<b):continue
            z=1<<idx;idx+=1
            axes[a]|=z;axes[b]|=z
            for i,j in [(a,b),(b,a)]:
                links[x*8+i]|=z
                links[(x^(1<<j))*8+i]|=z
    assert idx==1792
    out={}
    for k,n in [(1,1491),(3,49420)]:
        f=D/('classes.json.gz'if k==1 else 'master.txt.gz')
        raw=gzip.decompress(f.read_bytes())
        if k==1:
            c=json.loads(raw)['classes']
            raw=''.join(' '.join(map(str,e['word']))+'\n'for e in c).encode()
        assert len(raw.splitlines())==n
        for row in raw.splitlines():
            v=0
            es=list(map(int,row.split()))
            assert len(set(es))==len(es)==15
            for j in es:
                assert 0<=j<2048 and links[j].bit_count()==7
                v^=links[j]
            assert v.bit_count()==53 and min((a&v).bit_count()for a in axes)==k
        a='w'+str(k);(t/a).write_bytes(raw)
        out[a]=[n,solve.sha(raw),f.name]
    f=D/'geo.json'
    if record:f.write_text(json.dumps(dict(data=out),indent=1)+'\n')
    else:assert out==json.loads(f.read_bytes())['data']
if __name__=='__main__':
    if not __debug__:raise ValueError
    record='--record'in sys.argv
    with tempfile.TemporaryDirectory()as d:
        t=Path(d)
        inputrows(t,record)
        solve.D=D
        solve.work(t,record,2 if '--two'in sys.argv else 1)

"""Deterministic CPU spot check for the largest two index-zero opposite sweeps."""
from check import *
def sample(d,b,args):
    rows=[]
    for t in [103,104]:
        w=ck('o%d-0'%t)
        f=here/f'n{t}-0.bin.gz'
        g=sp.check_output([d/'grow'],input=gzip.decompress(f.read_bytes()))
        assert hashlib.sha256(g).hexdigest()==w['forest'][0]
        idx=[u*(w['physical'][0]-1)//256 for u in range(257)]
        dat=b'45 45 45 41 41 47\n'+b''.join(g[56*x:56*(x+1)] for x in idx)
        def test(cmd):
            x=sp.run(cmd,input=dat,capture_output=True,check=True)
            raw=[list(map(int,v.split()))for v in x.stdout.splitlines()]
            assert len(raw)==257 and all(r[-1]==0 for r in raw)
            return [r[:2]+r[3:5]+r[6:]for r in raw]
        z=test([b/'simd',b/'bank','512','unused'])
        if args:assert test([args[0],b/'bank','128',args[1]])==z
        rows.append([t,hashlib.sha256(json.dumps(z).encode()).hexdigest(),list(map(sum,zip(*z)))[-3:]])
    print(rows)
    if '--record'in sys.argv:(here/'sample.json').write_text(json.dumps(rows,indent=1)+'\n')
    else:assert rows==json.loads((here/'sample.json').read_bytes())
if __name__=='__main__':sample(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3:5])

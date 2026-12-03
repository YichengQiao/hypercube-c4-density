"""Rebuild the physical incidences independently of the generator."""
from geo import *
def run(t):
    s=cpu()
    sp.run(['g++','-O3','-std=c++20',D.parent/'prior/physical.cpp','-o',t/'phys'],check=True)
    out={}
    for k,(n,h,_)in json.loads((D/'geo.json').read_bytes())['data'].items():
        assert hashlib.sha256((t/k).read_bytes()).hexdigest()==h
        with (t/k).open('rb')as f:r=sp.check_output([t/'phys','6',k.split('_')[-1]],stdin=f)
        z=list(map(int,r.split()))
        assert n==z[0]==z[1]
        out[k]=z
    name=D/'physical.json'
    if '--record'in sys.argv:name.write_text(json.dumps(dict(cpu=cpu()-s,checked=out),indent=1)+'\n')
    else:assert json.loads(name.read_bytes())['checked']==out
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    run(Path(sys.argv[1]))

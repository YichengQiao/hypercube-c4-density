from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'radius'))
from generate import *
sys.path.insert(0,str(J/'phase83/top'))
import pilot,rare
def catalogues(t,rows,warm=None):
    code=inspect.getsource(pilot.build).replace('threshold=15;','threshold=17;')
    env=dict(vars(pilot));exec(code,env)
    env['build'](t)
    if warm:
        for f in ('seed','key'):
            (t/f).symlink_to(warm/f)
    else:
        # Reuse the seed and key builders only.
        sub=t/'subs';sub.mkdir();prepare(sub,[])
        for f in ('seed','key'):(sub/f).rename(t/f)
    rare.seedgen(t)
    for d,n in banks(rows):
        name=f's{d}_{n}'
        if warm and (warm/name).exists() and d<34:
            (t/name).symlink_to(warm/name);continue
        print('fresh',name,flush=True)
        exe='seed'if d<34 else 'rare'
        with (t/name).open('wb')as f:sp.run([t/exe,str(n),str(d)],stdout=f,check=True)
def run17(t,warm=None):
    rows=[r for r in groups(17)if r[0]>=11]
    catalogues(t,rows,warm)
    # The length-16 opposite minimum again permits an empty shore.
    geom(t,rows)
    return pack(t,rows)
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as tmp:
        a=run17(Path(tmp))
    assert a==json.load(gzip.open(HERE/'geometry.json.gz'))

"""Construct and check the 7+8, zero-column parity catalogue."""
import json,sys,subprocess as sp
from pathlib import Path
D=Path(__file__).resolve().parent
import importlib.util
spec=importlib.util.spec_from_file_location('arms83',D.parent/'arms/geo.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
cpu=g.cpu
def rows():
    for a in range(10,41,2):
        yield (a,7 if a<=22 else 8,a if a<=22 else 50-a)
def work(t,pilot=False,record=False):
    t.mkdir(exist_ok=True,parents=True);start=cpu()
    g.P=D;g.build(t)
    data={};stats={}
    for a,m,b in rows():
        s=cpu();k=f'w{a}'
        raw=sp.check_output([t/'upper',str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
        (t/f'b{a}').write_bytes(raw)
        p=sp.run([t/'join',str(m),str(50-b)]+(['pilot']if pilot else []),input=raw,check=True,capture_output=True)
        counts=list(map(int,p.stderr.split()))
        assert p.stdout.count(b'\n')==counts[-1]
        if not pilot:(t/k).write_bytes(p.stdout)
        data[k]=[counts[-1],g.sha(p.stdout),m]
        stats[k]=[raw.count(b'\n'),*counts]
        print(k,stats[k],cpu()-s,flush=True)
    rep=dict(counts=stats,data=data,cpu=cpu()-start)
    f=D/('pilot.json' if pilot else 'geo.json')
    if record:f.write_text(json.dumps(rep,indent=1)+'\n')
    else:assert all(json.loads(f.read_bytes())[k]==rep[k] for k in ('counts','data'))
if __name__=='__main__':
    if not __debug__:raise ValueError
    work(Path(sys.argv[1]).resolve(),'--pilot'in sys.argv,'--record'in sys.argv)

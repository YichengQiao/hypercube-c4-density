import json,sys,tempfile,subprocess,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase83'))
from audit83 import build
from itertools import product
sys.path.insert(0,str(D.parent/'unit'))
import solve
def main(t):
    assert __debug__
    record='--record'in sys.argv
    st=solve.geo.cpu()
    subprocess.run(['g++','-O3','-march=native','-std=c++20',D.parents[1]/'phase80/broad/peel.cpp','-o',t/'seed'],check=True)
    subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'core.cpp','-o',t/'extend'],check=True)
    raw=subprocess.check_output([t/'seed','12','21'])
    p=subprocess.run([t/'extend'],input=raw,capture_output=True,check=True)
    info=list(map(int,p.stderr.split()))
    b=p.stdout
    print(info,flush=True)
    assert info[0]==len(raw.splitlines()) and info[-1]==len(b.splitlines())
    E,H,A=build()
    for line in b.splitlines():
        z=0;w=set(map(int,line.split()));assert len(w)==15
        for e in w:z^=E[e]
        assert z.bit_count()==57
        assert sum((x&z).bit_count()==13 and min((y&z).bit_count()for y in side)==6 for x,side in zip(A,H))>=3
    out=dict(checked=dict(bank=solve.sha(raw),census=info),cpu=solve.geo.cpu()-st,
             data=dict(w=[info[-1],solve.sha(b),0]))
    f=D/'geo.json'
    if record:f.write_text(json.dumps(out,indent=2)+'\n')
    else:assert all(json.loads(f.read_bytes())[k]==out[k]for k in ('checked','data'))
    (t/'w').write_bytes(b)
    solve.D=D
    solve.work(t,record,2)
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as td:main(Path(td))

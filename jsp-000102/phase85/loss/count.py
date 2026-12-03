import json,sys,tempfile,subprocess,hashlib
from seed import D,E,keep,Path,combinations
from itertools import product
sys.path.insert(0,str(D.parent/'unit'))
import solve
def main(t):
    assert __debug__
    record='--record'in sys.argv
    st=solve.geo.cpu()
    subprocess.run(['g++','-O3','-march=native','-std=c++20',D.parents[1]/'phase80/broad/peel.cpp','-o',t/'seed'],check=True)
    raw=subprocess.check_output([t/'seed','11','20'])
    bank=[list(map(int,l.split()))for l in raw.splitlines()]
    core=[w for w in bank if keep(w)]
    assert len(core)==1
    w=core[0]
    one=allf=0
    for e in w:one^=E[e];allf|=E[e]
    assert one.bit_count()==37
    assert sorted((E[e]&one).bit_count()for e in w)==[3]*7+[4]*4
    # Check the stronger simplification of no three or four edited sides.
    assert all(not(E[e]&E[f]&E[g])for e,f,g in combinations(w,3))
    extra=[[g for g,s in E.items()if (s&allf).bit_count()==1 and s&E[e]&one]for e in w if (E[e]&one).bit_count()==4]
    ext=[]
    for R in product(*extra):
        if any(E[e]&E[f]for e,f in combinations(R,2)):continue
        z=one
        for e in R:z^=E[e]
        assert z.bit_count()==57
        ext.append(' '.join(map(str,w+list(R)))+'\n')
    b=''.join(ext).encode()
    out=dict(checked=dict(bank=solve.sha(raw),n=len(bank),core=w,extra=extra),cpu=solve.geo.cpu()-st,
             data=dict(w=[len(ext),solve.sha(b),0]))
    f=D/'geo.json'
    if record:f.write_text(json.dumps(out,indent=2)+'\n')
    else:assert all(json.loads(f.read_bytes())[k]==out[k]for k in ('checked','data'))
    (t/'w').write_bytes(b)
    solve.D=D
    solve.work(t,record,1)
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as td:main(Path(td))

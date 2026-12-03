"""Independent single-core run of the inherited pairing engine, threshold 37."""
from scan13 import *
def prepare(p):
    old=J/'phase72'
    e=(old/'repeat/engine.hpp').read_text().replace('matching(g,g,28)>28','matching(g,g,27)>27').replace('+s<36','+s<37')
    c=(old/'bulk/common.hpp').read_text().replace('#include "../repeat/engine.hpp"','').replace('popcount(H)==52','popcount(H)==51')
    s=(old/'bulk/scan.cpp').read_text().replace('#include "common.hpp"','')
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',p/'join'],input=(e+'\n'+c+'\n'+s).encode(),check=True)
    (p/'bank').write_bytes(subprocess.check_output([sys.executable,'-B',old/'bulk/sample.py','bank']))
    subprocess.run([sys.executable,'-B',D/'stream.py','--export',p/'cases'],check=True)
def main(a):
    t=cpu()
    with tempfile.TemporaryDirectory()as temp:
        p=a.work or Path(temp)
        if not(p/'join').exists():prepare(p)
        cases=(p/'cases').read_bytes().splitlines()[::a.stride]
        with (p/'res').open('wb')as fp:
            subprocess.run([p/'join',p/'bank','32','cpu'],input=b'\n'.join(cases)+b'\n',stdout=fp,timeout=a.wall,check=True)
        raw=(p/'res').read_bytes()
    out=[list(map(int,l.split()))for l in raw.splitlines()]
    assert [r[0]for r in out]==list(range(len(cases)))
    ck=dict(cases=len(cases),input=digest(b'\n'.join(cases)+b'\n'),result=digest(raw),sums=[sum(r[k]for r in out)for k in range(1,11)],residual=[r[0]*a.stride for r in out if r[-1]])
    rec=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(rec)
    dst=D/f'join{a.stride}.json'
    if a.record:dst.write_text(json.dumps(rec,indent=2)+'\n')
    else:assert ck==json.loads(dst.read_text())['checked']
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--stride',type=int,default=1);a.add_argument('--wall',type=int,default=240);a.add_argument('--work',type=Path);a.add_argument('--record',action='store_true')
    main(a.parse_args())

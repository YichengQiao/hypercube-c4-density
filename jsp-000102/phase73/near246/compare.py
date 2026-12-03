"""Pairwise comparison with a 32-case overlap control. CPU by default."""
from join import *
old=J/'phase72'
def code(k):
    if k==0:
        e=(old/'repeat/engine.hpp').read_text().replace('matching(g,g,28)>28','matching(g,g,popcount(H)-24)>popcount(H)-24').replace('+s<36','+s<88-popcount(H)')
        c=(old/'bulk/common.hpp').read_text().replace('#include "../repeat/engine.hpp"','').replace('popcount(H)==52','(popcount(H)==51||popcount(H)==52)')
        s=(old/'bulk/scan.cpp').read_text().replace('#include "common.hpp"','')
        return e+'\n'+c+'\n'+s
    return (old/'bulk/alternative.cpp').read_text().replace('popcount(sel)==52','(popcount(sel)==51||popcount(sel)==52)').replace('.count>28','.count>popcount(H[k])-24').replace('.count<=71','.count<=19+popcount(H[k])')
def compare(o):
    start=cpu();wall=time.monotonic()
    control=json.loads(gzip.decompress((D/'control.json.gz').read_bytes()))
    before=control['cases']
    ck0=json.loads((D/'join1.json').read_text())['checked']
    stats=[]
    with tempfile.TemporaryDirectory()as temp:
        p=o.work or Path(temp)
        if not (p/'cases').exists():prepare(p)
        dat=(p/'cases').read_bytes()
        assert digest(dat)==ck0['input']
        frame=dat+('\n'.join(before)+'\n').encode()
        tail=len(before)
        pt={}
        for k in range(2):
            cmd=['g++','-O3','-march=native','-std=c++20','-I'+str(old/'bulk'),'-x','c++','-','-o',p/'judge']
            call=[p/'judge',p/'bank','200','cpu']
            if o.ptx:
                name=['pass','other'][k]+'.ptx'
                call[-1]=o.ptx/name
                pt[name]=digest(call[-1].read_bytes())
                cmd+=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
            subprocess.run(cmd,input=code(k).encode(),check=True)
            out=subprocess.check_output(call,input=frame,timeout=85)
            allrows=out.splitlines(keepends=True)
            rows=[list(map(int,z.split()))for z in allrows]
            assert [s[0]for s in rows]==list(range(ck0['cases']+tail))
            if k==0 and not o.ptx:assert digest(b''.join(allrows[:-tail]))==ck0['result']
            assert [s[-3:]for s in rows[-tail:]]==control['results']
            A=[s[-3:]for s in rows[:-tail]]
            if not k:main=A
            else:assert main==A
            stats.append(dict(sha=digest(out),cpu=cpu()-start))
        assert [sum(v[i]for v in A)for i in range(3)]==ck0['sums'][-3:]
    ck=dict(cases=len(A),control=tail,frame=digest(frame),terminal=digest(json.dumps(A).encode()),sums=ck0['sums'][-3:])
    print(ck,round(cpu()-start,3))
    path=D/'dual.json'
    if o.record:path.write_text(json.dumps(dict(checked=ck,ptx=pt,stats=stats,cpu=cpu()-start,elapsed=time.monotonic()-wall,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),indent=2)+'\n')
    else:assert ck==json.loads(path.read_text())['checked']
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--work',type=Path)
    a.add_argument('--ptx',type=Path)
    a.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    a.add_argument('--record',action='store_true')
    compare(a.parse_args())

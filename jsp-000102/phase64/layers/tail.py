"""Compress matching comparisons by the two unedited gauges. Complete the three large bins."""
from physical import *
from replay import winner
import json,resource,subprocess,tempfile,time,sys

def main(record):
    t0=time.monotonic();c0=time.process_time();rows=[]
    prior=json.loads((P/'mixed-extended.json').read_bytes())['checked']['charts']
    with tempfile.TemporaryDirectory() as td:
        t=Path(td)
        for name in ('robust','defect'):
            subprocess.run(['g++','-std=c++20','-O3','-march=native',P/(name+'.cpp'),'-o',t/name],check=True)
        for q in prior:
            totals={int(s.split()[1]):int(s.split()[2]) for s in q['counts'] if s.startswith('T ')}
            remaining=sorted(set(totals)-set(q['all_relative']));axis=q['axis']
            if not remaining:continue
            raw=''.join(' '.join(map(str,as_bank(g)))+'\n' for g in shores(read('mixed.edges'),axis)).encode()
            with (t/'banks').open('wb') as f:subprocess.run([t/'defect','4','0','0','dump'],input=raw,stdout=f,check=True)
            with (t/'banks').open('rb') as f:
                while True:
                    off=f.tell()
                    if f.readline().startswith(b'X'):break
            for lb in remaining:
                with (t/'banks').open('rb',buffering=0) as f:
                    f.seek(off);line=subprocess.check_output([t/'robust',str(lb),'46'],stdin=f)
                n,target,npos,groups,fine,below,m,wa,ka,fa,wb,kb,fb,pi,tr,h,rev=map(int,line.split())
                assert n==lb and target==46 and npos==totals[lb] and fine<=npos and below<=fine
                r=dict(axis=axis,left_edges=n,threshold=target,positions=npos,groups=groups,exact_fallback=fine,below=below)
                if below:
                    z=dict(left_edges=n,matching=m,switches=[[wa,ka,fa],[wb,kb,fb]],pi=pi,translation=tr,heavy=h,reversed=rev)
                    g,info=winner('mixed',axis,'extended',z);z['physical']=info;r['minimizer']=z
                    if record:write(f'tail-{axis}-{n}.edges',g)
                    assert read(f'tail-{axis}-{n}.edges')==g
                rows.append(r);print(r,flush=True)
    cost=resource.getrusage(resource.RUSAGE_CHILDREN)
    costs=dict(cpu_seconds=round(time.process_time()-c0+cost.ru_utime+cost.ru_stime,3),wall_seconds=round(time.monotonic()-t0,3),
        peak_kib=max(cost.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    f=P/'tail.json'
    if record:f.write_text(json.dumps(dict(checked=rows,cost=costs),indent=1)+'\n')
    else:assert rows==json.loads(f.read_bytes())['checked']
    print(costs)
if __name__=='__main__':main('--record' in sys.argv)

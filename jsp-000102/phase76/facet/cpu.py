"""Sample terminal with host greedy-only prefilter and no CUDA acceleration."""
from prepare import *
import time,resource
def run(d,g):
    start=time.monotonic()
    exe=d/'host'
    subprocess.run(['g++','-std=c++20','-march=native','-O3',g/'scan.cpp','-o',exe],check=True)
    samples=[]
    for name in ['four-0','others-4','heavy-18']:
        f=d/(name+'.out')
        # Highest room count in first 64 positions, to test the final inequalities.
        with f.open() as s:best=max((list(map(int,s.readline().split()))for _ in range(64)),key=lambda r:r[-2])
        with (d/(name+'.in')).open() as s:
            header=s.readline()
            for _ in range(best[0]+1):line=s.readline()
        v=subprocess.run([exe,d/'bank','1','cpu'],input=(header+line).encode(),capture_output=True,check=True)
        out=list(map(int,v.stdout.split()))
        assert len(best)==len(out)==11 and out[0]==out[-1]==0
        assert all(best[k]==out[k] for k in (1,3,4,6,7,8,9,10))
        samples.append([name,best[0],out])
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    report=dict(checked=samples,cpu=time.process_time()+r.ru_utime+r.ru_stime,wall=time.monotonic()-start,rss_kib=r.ru_maxrss)
    print(report)
    f=P/'cpu.json'
    if '--record'in sys.argv:f.write_text(json.dumps(report,indent=1)+'\n')
    assert json.loads(f.read_text())['checked']==samples
if __name__=='__main__':run(*map(Path,sys.argv[1:3]))

from record import *
from tempfile import TemporaryDirectory
from collections import defaultdict
import resource,time
def roots(t):
    src=(R/'seed.cpp').read_text().replace('t<=12','t<=15')
    (t/'seed.cpp').write_text(src)
    sp.run(['g++','-I',str(R),'-O3','-std=c++20','-mpopcnt',t/'seed.cpp','-o',t/'seed'],check=True)
    for d,n in ((28,11),(30,12)):
        assert sp.check_output([t/'seed',str(n),str(d)])==b''
    sp.run(['g++','-O3','-mpopcnt','-std=c++20',P/'core.cpp','-o',t/'core'],check=True)
    proof=sp.check_output(t/'core',text=True)
    assert list(map(int,proof.splitlines()[-1].split()))==[10,20,0]
    print(proof)
def check(t):
    roots(t);build(t)
    valid=prep(t,t,[13])
    assert all(k==1 and b==36 for v,a,b,k,*_ in groups(15)if v==13 and a==6)
    assert valid==[r for r in groups(15)if r[0]==13 and r[1]!=6]
    mid.groups=lambda _:valid
    mid.trial(t,[13],skip=False)
    data,plans=json.loads(gzip.decompress((P/'v13.gz').read_bytes()))
    assert charts(t)==data
    worker=pricing(t)
    buckets=defaultdict(list)
    for word,(cfg,r) in zip(data['words'],plans,strict=True):
        buckets[tuple(cfg)].append((word,r))
    for cfg,rows in buckets.items():
        w,exp=zip(*rows)
        out=worker.price(t,w,cfg)
        assert out==list(exp)
        assert all(len(r)==8 and r[-2:]==[0,1] and 0<=r[-4]<cfg[0] for r in out)
    print('verified',len(plans),'nodes',sum(z[-1][-4]for z in plans))
if __name__=='__main__':
    if not __debug__ or sys.argv[1:]:raise ValueError('use python3 -B replay.py')
    s=time.monotonic()
    with TemporaryDirectory()as t:check(Path(t))
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('CPU_s',round(time.process_time()+sum(u[:2]),3),'elapsed_s',round(time.monotonic()-s,3),'peak_child_KiB',u.ru_maxrss)

from wedge import *
from collections import defaultdict
def check_parallel(t,w):
    assert w==[8*x+7 for x in range(16)]+[8*143+j for j in (4,5,6)]
    assert 0x6996==sum(1<<x for x in range(16)if x.bit_count()%2)
    # Actual square locations by explicit 4-slot traversal.
    fs=set()
    for i in range(8):
        for j in range(i+1,8):
            for x in range(256):
                if x&(1<<i | 1<<j):continue
                F=[8*x+i,8*x+j,8*(x^(1<<j))+i,8*(x^(1<<i))+j]
                if sum(e in w for e in F)%2:fs.add((x,i,j))
    expect={(x,j,7)for x in range(15)for j in (4,5,6)}
    expect.update((143^(1<<i),i,j)for i in range(4)for j in (4,5,6))
    assert len(fs)==57 and fs==expect
    sp.run(['g++','-std=c++20','-O3','-march=native',D/'parallel.cpp','-o',t/'par'],check=True)
    p=sp.run([t/'par'],capture_output=True,check=True)
    assert not p.stdout and list(map(int,p.stderr.split()))==[1408,0,0]
    print('parallel row, bottom orbits / score / open cases',p.stderr.decode().strip())

def verify(t,full=True):
    geo=json.load(gzip.open(D/'geometry.json.gz'))
    if full:assert run(t)==geo
    W=geo['words'];plans=json.load(gzip.open(D/'plans.json.gz'))
    assert len(W)==len(plans)==1370 and plans.count(None)==1 and plans[678] is None
    check_parallel(t,W[678][1])
    work=defaultdict(list)
    for i,p in enumerate(plans):
        if p:
            c,e=p
            assert good(c,e)
            work[tuple(c)].append(i)
    build(t);seen=0;nodes=0
    for cfg,ids in work.items():
        ans=runprice(t,[W[i]for i in ids],cfg)
        for i,r in zip(ids,ans,strict=True):
            assert good(cfg,r) and plans[i][1]==r
            seen+=1;nodes+=r[4]
    assert seen==1369
    print('wedge rows',seen,'nodes',nodes,'including parallel row',seen+1)
if __name__=='__main__':
    if not __debug__ or sys.argv[1:] not in ([],['--prices-only']):raise SystemExit(2)
    s=cpu();wall=time.monotonic()
    with tempfile.TemporaryDirectory()as tmp:verify(Path(tmp),not sys.argv[1:])
    print('CPU seconds',round(cpu()-s,3),'elapsed seconds',round(time.monotonic()-wall,3),
          'child RSS KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)

"""Rebuild the complete geometric cover and check all successful plans."""
import argparse,resource,tempfile,time,json,gzip
from collections import defaultdict
from pathlib import Path
import price as F
from combine import seeds,compile,trial,combine
HERE=Path(__file__).resolve().parent
V=[5,7,9,11,13]
def read(path):
    return json.loads(gzip.decompress((HERE/path).read_bytes()))
def proofs(t,words,cert):
    buckets=defaultdict(list)
    for item,(cfg,row) in zip(words,cert,strict=True):
        assert len(item[1])==len(set(item[1]))==17 and len(cfg)==5 and cfg[-1]==0
        buckets[tuple(cfg[:4])].append((item,row))
    nodes=0
    for cfg,ws in buckets.items():
        print(cfg,len(ws),flush=True)
        for b in range(0,len(ws),500):
            inputs,expected=zip(*ws[b:b+500])
            a=F.price(t,inputs,cfg)
            for r,q in zip(a,expected,strict=True):
                assert r==q and len(r)==8 and r[-2:]==[0,1] and 0<=r[-4]<cfg[0]
                nodes+=r[-4]
    print('certified rows',len(words),'nodes',nodes,flush=True)
def run(t,args):
    data=read('mid.gz')
    if not args.prices:
        seeds(t);compile(t)
        trial(t,V+[3],skip=False)
        assert combine(t,V)==data
        assert combine(t,[3])==read('three.gz')
    if not args.geometry:
        F.build(t)
        proofs(t,data['words'],read('plans.gz'))
if __name__=='__main__':
    if not __debug__:raise ValueError('run without -O')
    arg=argparse.ArgumentParser()
    grp=arg.add_mutually_exclusive_group()
    grp.add_argument('--geometry',action='store_true')
    grp.add_argument('--prices',action='store_true')
    args=arg.parse_args();s=time.monotonic()
    with tempfile.TemporaryDirectory()as d: run(Path(d),args)
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('CPU_s',round(time.process_time()+sum(u[:2]),3),'elapsed_s',round(time.monotonic()-s,3),'peak_child_KiB',u.ru_maxrss)

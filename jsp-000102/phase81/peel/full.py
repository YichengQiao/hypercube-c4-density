"""Full geometry on a single host. Each shard has its own verifiable receipt."""
import gzip,sys,time,resource,tempfile,hashlib,subprocess,json,math,argparse
from pathlib import Path
from replay import cpu,P
LIMIT=2_000_000_000
def main(d,opt):
    start=cpu();t=time.monotonic()
    exe=d/'pilot'
    limit=opt.seconds
    def lockmem():
        resource.setrlimit(resource.RLIMIT_AS,(LIMIT,LIMIT))
        remaining=math.floor(limit-cpu_saved)
        resource.setrlimit(resource.RLIMIT_CPU,(max(remaining,1),max(remaining,1)))
    subprocess.run(['g++','-std=c++20','-O3','-march=native',P/'pilot.cpp','-o',exe],check=True)
    seen=set();moved=set();short=set();checked={};timings={}
    Y=json.loads((P/'pilot.json').read_bytes())['checked']
    for i in range(100):
        o=d/f'o{i}.gz'
        f=d/f's{i}.json'
        if f.exists() and o.exists() and opt.resume:
            x=json.loads(f.read_bytes());bundle=gzip.decompress(o.read_bytes())
            assert hashlib.sha256(bundle).hexdigest()==x['sha256']
            timings[str(i)]=x.pop('cpu')
        else:
            cpu_saved=cpu()-start
            if cpu_saved+10>limit:raise RuntimeError('stopped before CPU limit')
            res=subprocess.run([exe,'100',str(i),'1'],capture_output=True,check=True,preexec_fn=lockmem)
            counts=[list(map(int,s.split()))for s in res.stderr.splitlines()]
            bundle=res.stdout
            x=dict(counts=counts,sha256=hashlib.sha256(bundle).hexdigest())
            o.write_bytes(gzip.compress(bundle,compresslevel=2,mtime=0))
            timings[str(i)]=round(cpu()-start-cpu_saved,4)
            f.write_text(json.dumps({**x,'cpu':timings[str(i)]}))
        if f'p{i}' in Y:assert Y[f'p{i}']==x
        checked[str(i)]=x
        for line in bundle.splitlines():
            z=int(chr(line[0]))
            (seen,short,moved)[z].add(line[2:].strip())
        assert not (short&seen or moved&seen or moved&short)
        print(i,x['counts'][-1],len(seen),cpu()-start,flush=True)
    assert sum(s['counts'][7][1] for s in checked.values())==12784
    distinct={}
    for k,q in zip(('keep','short','move'),(seen,short,moved)):
        data=b''.join(r+b'\n'for r in sorted(q))
        (d/k).write_bytes(data)
        distinct[k]=dict(rows=len(q),sha256=hashlib.sha256(data).hexdigest())
    return dict(checked=dict(shards=checked,distinct=distinct),
                cpu=cpu()-start,wall=time.monotonic()-t,timings=timings,
                peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                peak_parent_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('dir',type=Path);ap.add_argument('--seconds',type=int,default=600)
    ap.add_argument('--resume',action='store_true');ap.add_argument('--record',action='store_true')
    a=ap.parse_args();a.dir.mkdir(exist_ok=True,parents=True)
    r=main(a.dir.resolve(),a)
    print(r['checked']['distinct'],r['cpu'],r['wall'],r['peak_child_kib'],r['peak_parent_kib'])
    f=P/'full.json'
    if a.record:f.write_text(json.dumps(r,separators=(',',':'))+'\n')
    assert r['checked']==json.loads(f.read_bytes())['checked']

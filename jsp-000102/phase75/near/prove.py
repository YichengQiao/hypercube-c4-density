"""Full 132+130 and 131+131 far-sheet compatibility windows."""
from inspect75 import *
import subprocess,argparse,os
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def run(o):
    begin=time.monotonic();start=cpu()
    data=json.loads(gzip.decompress((N/'domain.json.gz').read_bytes()))['checked']
    for key in o.keys:
        mode,index=key[0],int(key[1]);root=o.d.resolve()/mode;desc=data[mode]
        for name in [str(index),'s'+str(index),'132','130b']:
            assert sha((root/name).read_bytes())==desc['sha'][name]
        s=desc['shapes'][index];sizes=s['pop'];a=o.start;b=min(o.stop,s['s']);t=cpu();w=time.monotonic()
        args=[o.executable.resolve(),o.ptx.resolve(),str(index),'/dev/null',str(a),str(b),str(o.batch)]
        outp=root/f'out{key}_{a}_{b}'
        with outp.open('wb')as f:
            p=subprocess.run(args,cwd=root,stdout=f,stderr=subprocess.PIPE,timeout=max(1,o.limit-(time.monotonic()-begin)))
        if p.returncode:print(p.stderr[-2000:]);p.check_returncode()
        rows=[list(map(int,line.split()))for line in outp.read_bytes().splitlines()]
        assert [r[0]for r in rows]==list(range(a,b))
        for v in rows:
            assert len(v)==19 and v[1]==s['n']and v[2:4]==sizes[v[0]]
            assert v[4]==2*v[1]*v[2]and v[7]==2*v[1]*v[3]and v[13]>=v[14]>=v[15]>=v[17]>=v[16]
        totals=list(map(sum,zip(*rows)))[4:]
        unresolved=sorted(v for v in p.stderr.decode().splitlines()if v.startswith('OPEN'))
        assert len(unresolved)==totals[12]
        ck=dict(key=key,begin=a,end=b,rows=rows,totals=totals,open=unresolved)
        v=dict(checked=ck,cpu_s=cpu()-t,wall_s=time.monotonic()-w,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,ptx=sha(o.ptx.read_bytes()),binary=sha(o.executable.read_bytes()))
        f=N/f'{key}-{a}-{b}.json.gz'
        if o.alt:
            primary=json.loads(gzip.decompress(f.read_bytes()))['checked']
            assert [r[14:17] for r in primary['rows']]==[r[14:17] for r in rows]
            f=N/('alt-'+f.name)
        if o.record:f.write_bytes(gzip.compress(json.dumps(v).encode(),mtime=0))
        if f.exists():assert json.loads(gzip.decompress(f.read_bytes()))['checked']==ck
        print(key,a,b,totals[10:],v['cpu_s'],v['wall_s'],flush=True)
    print(cpu()-start,time.monotonic()-begin)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ['d','executable','ptx']:p.add_argument(name,type=Path)
    p.add_argument('keys',nargs='+')
    for name,num in [('limit',600),('batch',128),('start',0),('stop',999)]:p.add_argument('--'+name,type=int,default=num)
    p.add_argument('--record',action='store_true')
    p.add_argument('--alt',action='store_true')
    run(p.parse_args())

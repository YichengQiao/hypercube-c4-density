"""Apply the phase 80 physical necessary tests to shortest words."""
from pathlib import Path
from replay import P,cpu
import argparse,gzip,hashlib,json,math,sys,subprocess,resource,time
B=P.parents[1]/'phase80/connected'
sys.path.insert(0,str(B))
import field
def sha(data):return hashlib.sha256(data).hexdigest()
def finish(d,opt):
    start=cpu();t=time.monotonic()
    if opt.sample:
        data=gzip.decompress((d/'o0.gz').read_bytes()).splitlines()
        W=[r[2:].strip()for r in data if r.startswith(b'0 ')][::8]
    else:
        info=json.loads((P/'full.json').read_bytes())['checked']['distinct']['keep']
        raw=(d/'keep').read_bytes()
        W=raw.splitlines()
        assert sha(raw)==info['sha256'] and len(W)==info['rows']
    field.make(d)
    if not opt.early:
        subprocess.run(['g++','-O3','-march=native','-std=c++20',P.parents[1]/'phase79/lights/local.cpp','-o',d/'local'],check=True)
    subprocess.run(['g++','-O3','-march=native','-std=c++20',B/'mark.cpp','-o',d/'mark'],check=True)
    compiled=cpu()-start
    checks=[];remains=[];timings=[]
    def lockmem():
        resource.setrlimit(resource.RLIMIT_AS,(2_000_000_000,2_000_000_000))
        limit=max(math.floor(opt.seconds-saved),1)
        resource.setrlimit(resource.RLIMIT_CPU,(limit,limit))
    def run(exe,args,data):
        return subprocess.run([d/exe,*map(str,args)],input=data,capture_output=True,check=True,preexec_fn=lockmem).stdout
    for i in range(0,len(W),2000):
        saved=cpu()-start
        if saved+2>opt.seconds:raise RuntimeError('stopped before CPU limit')
        ff=d/f'term-{int(opt.sample)}-{int(opt.early)}-{i}.json'
        raw=b'\n'.join(W[i:i+2000])+b'\n'
        if opt.resume and ff.exists():
            q,elapsed,tail=json.loads(ff.read_bytes())
            assert q['input']==sha(raw)
        else:
            data=run('mark',[],raw)
            n=sum(int(s.split(b' ',2)[1])for s in data.splitlines())
            q={'start':i,'words':min(2000,len(W)-i),'input':sha(raw),'labels':n,'mark':sha(data)}
            elapsed=[cpu()-start-saved]
            for dep in [6,18,30]:
                saved=cpu()-start
                result=run('local' if dep==6 and not opt.early else 'field',[1,dep],data)
                shrink=[];z=nodes=0
                for a,b in zip(data.splitlines(),result.splitlines(),strict=True):
                    x,y=a.split(b' ',17),b.split()
                    assert x[:2]==y[:2]
                    nodes+=int(y[2]);z+=len(y)-3
                    if y[3:]:
                        assert set(y[3:])<=set(x[-1].split())
                        shrink.append(b' '.join([x[0],str(len(y)-3).encode(),*x[2:17],*y[3:]])+b'\n')
                q[str(dep)]=dict(digest=sha(result),nodes=nodes,rows=len(shrink),labels=z)
                data=b''.join(shrink)
                elapsed.append(cpu()-start-saved)
            tail=[]
            for line in data.splitlines():
                idx,n,*row=map(int,line.split());assert W[i+idx]==b' '.join(str(x).encode()for x in row[:15])
                tail.append([i+idx,n,*row])
            ff.write_text(json.dumps([q,elapsed,tail]))
        remains+=tail;checks.append(q);timings.append(elapsed)
        print(i,q['labels'],q['6']['labels'],q['18']['labels'],q['30']['labels'],cpu()-start,flush=True)
    total=[len(W),sum(q['labels'] for q in checks),*[sum(q[str(dep)]['labels']for q in checks) for dep in (6,18,30)]]
    return dict(checked=dict(total=total,batches=checks,remaining=remains),compile=compiled,
            cpu=cpu()-start,wall=time.monotonic()-t,timings=timings,
            peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
            peak_parent_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('dir',type=Path)
    ap.add_argument('--seconds',type=float,default=210)
    for word in ['resume','record','sample','early']:ap.add_argument('--'+word,action='store_true')
    opt=ap.parse_args()
    r=finish(opt.dir,opt)
    print(r['checked']['total'],r['cpu'],r['peak_child_kib'])
    f=P/(('short.json' if opt.early else 'plain.json') if opt.sample else 'judge.json')
    if opt.record:f.write_text(json.dumps(r,separators=(',',':'))+'\n')
    assert r['checked']==json.loads(f.read_bytes())['checked']


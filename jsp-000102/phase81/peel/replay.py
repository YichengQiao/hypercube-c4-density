"""Sample only; never attempts the unthinned directory."""
import sys,time,resource,tempfile,hashlib,subprocess,json
from pathlib import Path
P=Path(__file__).resolve().parent
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return u.ru_utime+u.ru_stime+time.process_time()
def replay(td):
    start=cpu()
    timings={}
    checked={}
    for b in ('pilot','sample','last'):
        f=(P if b!='last' else P.parents[1]/'phase80/connected')/(b+'.cpp')
        subprocess.run(['g++','-std=c++20','-O3','-march=native',f,'-o',td/b],check=True)
    timings['compile']=cpu()-start
    def run(name,b,args=(),std=b''):
        t=cpu()
        a=subprocess.run([td/b,*map(str,args)],input=std,timeout=32,capture_output=True,check=True)
        timings[name]=cpu()-t
        counts=[list(map(int,s.split()))for s in a.stderr.splitlines()]
        checked[name]=dict(counts=counts,sha256=hashlib.sha256(a.stdout).hexdigest())
        print(name,counts[-1],timings[name],flush=True)
        return a.stdout
    ref=run('reference','last',[3],run('precursors','sample',[14,23,1000]))
    mod1000=[]
    for r in (0,1,2):
        u=run('short'+str(r),'pilot',[1000,r])
        v=run('lookahead'+str(r),'pilot',[1000,r,1])
        assert u==v
        if r==0: assert ref==b''.join(t[2:]for t in v.splitlines(keepends=True))
        mod1000.append(set(v.splitlines()))
    union=set()
    for r in (0,33,67):
        v=run('p'+str(r),'pilot',[100,r,1])
        lines=set(v.splitlines())
        if not r:assert mod1000[0]<=lines
        union |= lines
    checked['unique']=len(union)
    checked['unique_keep']=sum(t.startswith(b'0 ')for t in union)
    return dict(checked=checked,cpu=timings,cpu_total=cpu()-start,
                peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    with tempfile.TemporaryDirectory() as td:o=replay(Path(td))
    path=P/'pilot.json'
    if '--record' in sys.argv:path.write_text(json.dumps(o,indent=2)+'\n')
    assert json.loads(path.read_bytes())['checked']==o['checked']
    print(o['checked']['unique_keep'],o['cpu_total'],o['peak_child_kib'])

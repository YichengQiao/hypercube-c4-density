from verify import *
import subprocess,tempfile,resource,time,shutil
def cpu():
    a=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+a.ru_utime+a.ru_stime
def run(pilot,record):
    t=cpu()
    seeds=[J/'phase56/layers-a/pool-299-0.edges',J/'phase62/layers/source-legal.edges',D/'nonodd.edges']
    sources=[stats(p)for p in seeds]
    assert all(s['e']==682 for s in sources)
    data=(str(len(seeds))+'\n'+''.join(p.read_text().strip()+'\n' for p in seeds)).encode()
    episodes=4 if pilot else 200;steps=4000
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'walk'
        subprocess.run(['g++','-std=c++20','-march=native','-O3',D/'walk.cpp','-o',exe],check=True)
        s=cpu()
        res=subprocess.check_output([exe,str(episodes),str(steps),td],input=data,timeout=85)
        duration=cpu()-s
        out={}
        for p in sorted(Path(td).glob('*.edges')):
            out[p.name]=stats(p)
            if (record and not pilot)or out[p.name]['e']>=683:shutil.copyfile(p,D/p.name)
    ck=dict(sources=sources,steps=steps,episodes=episodes,run=res.decode().splitlines(),outputs=out)
    d=dict(checked=ck,compute_s=duration,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=D/('pilot.json'if pilot else 'result.json')
    if record:dest.write_text(json.dumps(d,indent=1)+'\n')
    if dest.exists():assert json.loads(dest.read_text())['checked']==ck
    print(res.decode(),duration,d['cpu_s'],d['peak_kib'])
if __name__=='__main__':run('--pilot'in sys.argv,'--record'in sys.argv)

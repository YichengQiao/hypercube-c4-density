"""Rebuild all eight coordinate-price Lean modules in an initially empty directory."""
from pathlib import Path
import argparse,ctypes,hashlib,json,os,shutil,subprocess,tempfile,time
HERE=Path(__file__).resolve().parent;MID=HERE.parents[1]/'phase63/global';PREV=HERE.parents[1]/'phase62/global'
def run(exe):
    exe=Path(exe).resolve()
    version=subprocess.check_output([exe,'--version'],text=True).strip();assert 'version 4.19.0' in version
    ans=[]
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);env=dict(os.environ,LEAN_PATH=str(d))
        for name,src in [('Full62',PREV),('Lift62',PREV),('Parity63',MID),('Triple63',MID),('Matching64',HERE),('PriceData64',HERE),('PhysicalPrice64',HERE),('FacePrice64',HERE)]:
            f=src/(name+'.lean');shutil.copyfile(f,d/f.name);start=time.monotonic()
            if os.name!='nt':
                import resource
                old=resource.getrusage(resource.RUSAGE_CHILDREN)
            proc=subprocess.Popen([exe,'-j','1','-DwarningAsError=true','-o',name+'.olean',f.name],cwd=d,env=env,
                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            out=proc.communicate()[0];dt=time.monotonic()-start
            if proc.returncode:raise ValueError(out)
            rows=out.splitlines();assert ((rows and name!='PriceData64') or (not rows and name=='PriceData64')) and all('depends on axioms:' in r and
                 all(a in (['propext','Classical.choice','Quot.sound']+(['Lean.ofReduceBool'] if name in ('PhysicalPrice64','FacePrice64') else [])) for a in r.split('[')[1].split(']')[0].split(', ')) for r in rows)
            if os.name=='nt':
                from ctypes import wintypes
                ts=[ctypes.c_uint64() for _ in range(4)];assert ctypes.windll.kernel32.GetProcessTimes(
                    wintypes.HANDLE(int(proc._handle)),*[ctypes.byref(n) for n in ts])
                cpu=(ts[2].value+ts[3].value)/1e7;rss=None
            else:
                new=resource.getrusage(resource.RUSAGE_CHILDREN);cpu=new.ru_stime+new.ru_utime-old.ru_stime-old.ru_utime;rss=new.ru_maxrss
            ans.append(dict(module=name,sha256=hashlib.sha256(f.read_bytes()).hexdigest(),axioms=rows,
                            cpu=round(cpu,3),wall=round(dt,3),rss_kib=rss))
    return dict(version=version,modules=ans)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',default=shutil.which('lean'));p.add_argument('--record',action='store_true')
    a=p.parse_args();v=run(a.lean);f=HERE/'price-kernel.json'
    if a.record:f.write_text(json.dumps(v,indent=1)+'\n')
    else:
        old=json.loads(f.read_bytes())['modules']
        for i,j in zip(v['modules'],old,strict=True):assert all(i[k]==j[k] for k in ('module','sha256','axioms'))
    print([(i['module'],i['cpu'],i['wall']) for i in v['modules']])



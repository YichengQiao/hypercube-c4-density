"""All candidate 15-edit words for 55 even squares with one crossing defect."""
import subprocess as sp,time,resource,hashlib,json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+u.ru_utime+u.ru_stime
def work(t,record):
    start=cpu()
    s=(J/'phase81/five/gauge.cpp').read_text().replace('53','55').replace('106','110')
    lo=s.index('       if(delta==0)')
    hi=s.index('       if(h<3')
    s=s[:lo]+s[hi:]
    (t/'g.cpp').write_text(s)
    for name,f in [('u',J/'phase81/axis/upper.cpp'),('a',D/'layer.cpp'),('g',t/'g.cpp')]:
        sp.run(['g++','-std=c++20','-O3','-march=native','-I',str(D),str(f),'-o',str(t/name)],check=True)
    hashes={};reports={}
    for d in [24,26,28,30]:
        m,z=(7,d)if d<=26 else(8,54-d)
        v=sp.check_output([t/'u',str(m),str(3*m-z//2)],stderr=sp.DEVNULL)
        a=sp.check_output([t/'a',str(d)],input=v)
        q=sp.run([t/'g'],check=True,input=a,capture_output=True)
        b=q.stdout;k='w'+str(d)
        N,E,K=map(int,q.stderr.split())
        assert a.count(b'\n')==N and b.count(b'\n')==K
        (t/k).write_bytes(b)
        hashes[k]=[K,hashlib.sha256(b).hexdigest(),d]
        reports[k]=[v.count(b'\n'),N,E,K]
        print(d,reports[k],flush=True)
    rec=dict(data=hashes,counts=reports)
    f=D/'geo.json'
    if record:f.write_text(json.dumps(dict(cpu=cpu()-start,**rec),indent=1)+'\n')
    else:assert all(json.loads(f.read_bytes())[k]==a for k,a in rec.items())
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True)
    work(t,'--record'in sys.argv)

"""Fixed small sample for planning resources only."""
import json,subprocess,sys,tempfile,hashlib,resource,time
from pathlib import Path
P=Path(__file__).resolve().parent
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return u.ru_utime+u.ru_stime+time.process_time()
def main(d):
    previous=P.parents[1]/'phase79/lights'
    for f in (P/'pilot.cpp',P.parents[1]/'phase80/connected/mark.cpp',previous/'local.cpp'):
        subprocess.run(['g++','-O3','-march=native','-std=c++20',f,'-o',d/f.stem],check=True)
    result={}
    costs={}
    def call(name,args,src,task=None):
        t=cpu()
        z=subprocess.run([d/name,*map(str,args)],input=src,capture_output=True,check=True,timeout=15)
        costs[task or name]=cpu()-t
        result[task or name]=hashlib.sha256(z.stdout).hexdigest()
        return z.stdout
    S=[s[2:]for s in call('pilot',[1000,0,1],b'').splitlines(keepends=True)if s.startswith(b'0 ')]
    assert len(S)==1836
    sample=S if '--more' in sys.argv else S[::23]
    marks=call('mark',[],b''.join(sample))
    result['marks']=sum(int(s.split()[1])for s in marks.splitlines())
    marks2=call('local',[1,6],marks)
    result['post_local']=sum(len(s.split())-3 for s in marks2.splitlines())
    if '--more' in sys.argv:
        sys.path.insert(0,str(P.parents[1]/'phase80/connected'))
        import field
        field.make(d)
        shrunk=[]
        for a,b in zip(marks.splitlines(),marks2.splitlines(),strict=True):
            x,y=a.split(),b.split()
            assert x[:2]==y[:2]
            if y[3:]:shrunk.append(b' '.join([x[0],str(len(y)-3).encode(),*x[2:17],*y[3:]])+b'\n')
        m3=call('field',[1,18],b''.join(shrunk))
        result['post_field']=sum(len(s.split())-3 for s in m3.splitlines())
        tail=[]
        for a,b in zip(shrunk,m3.splitlines(),strict=True):
            x,y=a.split(),b.split()
            assert x[:2]==y[:2]
            if y[3:]:tail.append(b' '.join([x[0],str(len(y)-3).encode(),*x[2:17],*y[3:]])+b'\n')
        result['tail']=[s.decode().strip()for s in tail]
        m4=call('field',[1,30],b''.join(tail),'deep')
        result['post_deep']=sum(len(s.split())-3 for s in m4.splitlines())
    return dict(checked=result,cpu=costs)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    t=cpu()
    with tempfile.TemporaryDirectory()as d:r=main(Path(d))
    r['total_cpu']=cpu()-t
    f=P/('more.json' if '--more' in sys.argv else 'density.json')
    if '--record' in sys.argv:f.write_text(json.dumps(r,indent=2)+'\n')
    assert r['checked']==json.loads(f.read_bytes())['checked']
    print(r)

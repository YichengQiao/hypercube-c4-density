from pathlib import Path
import subprocess as sp,resource,json,sys,time,hashlib
D=Path(__file__).resolve().parent;J=D.parents[1]
def cpu():
    r=resource.getrusage(-1)
    return time.process_time()+r.ru_utime+r.ru_stime
def make(t):
    s=(J/'phase85/three/geo.py').read_text()
    env=dict(J=J);exec("if True:\n"+s[s.index("    s=(J/"):s.index("    (t/'g.cpp')")],env)
    s=env['s'].replace('57','59').replace('114','118').replace('dir[7]==3','dir[7]==5').replace('dir+8)<3','dir+8)<5')
    s=s.replace('  ++G;','''  ++G;
  bool zero=0;for(int e:w)zero|=hit[e]==7;
  ''' ).replace('for(int e:w)cout','cout<<zero<<" ";for(int e:w)cout')
    extra=(J/'phase85/three/extend.cpp').read_text().replace('limit=root?4:3','limit=(final<=7?3:4)')
    (t/'g.cpp').write_text((s+extra).replace('15','17'))
    for src,out in [(t/'g.cpp','g'),(J/'phase81/axis/upper.cpp','u')]:
        sp.run(['g++','-std=c++20','-march=native','-O3','-I',D,src,'-o',t/out],check=True)
def trial(t,n,a,k):
    st=cpu()
    raw=sp.check_output([t/'u',str(17-n),str(3*(17-n)-(54-a)//2)],stderr=sp.DEVNULL).splitlines(True)
    k=min(k,len(raw));sample=[raw[len(raw)*(2*i+1)//(2*k)]for i in range(k)]
    r=sp.run([t/'g',str(n),str(a),'0'],input=b''.join(sample),capture_output=True,check=True)
    trace=list(map(int,r.stderr.split()))
    lines=r.stdout.splitlines();assert len(lines)==trace[-1]
    zero=sum(l.startswith(b'1')for l in lines)
    row=[n,a,len(raw),k,*trace,zero,hashlib.sha256(r.stdout).hexdigest()]
    print(row[:-1],round(cpu()-st,2),flush=True);return row
if __name__=='__main__':
    assert __debug__
    t=Path(sys.argv[1]);st=cpu();t.mkdir(exist_ok=True);make(t)
    rec=[trial(t,n,a,k)for n,k in [(6,300),(7,100),(8,6)]for a in (24,26,28,30)]
    p=D/'sample.json'
    if '--record'in sys.argv:p.write_text(json.dumps(dict(checked=rec,cpu=cpu()-st),indent=1)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==rec

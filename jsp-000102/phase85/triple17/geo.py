"""All three-crossing horizontal words of length 17 at 57 defects."""
import json,sys,subprocess as sp,time,resource,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def cpu():
    r=resource.getrusage(-1)
    return time.process_time()+r.ru_utime+r.ru_stime
def sha(x):return hashlib.sha256(x).hexdigest()
def rep(k,x,st):
    f=D/(k+'.json')
    if '--record'in sys.argv:
        f.write_text(json.dumps(dict(checked=x,cpu=cpu()-st,rss=resource.getrusage(-1).ru_maxrss),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==x
def edit(s,x,y):
    assert x in s,x
    return s.replace(x,y)
def cc(t,name,s):
    (t/(name+'.cpp')).write_text(s)
    sp.run(['g++','-std=c++20','-march=native','-O3','-I',D,t/(name+'.cpp'),'-o',t/name],check=True)
def make(t):
    v=(D.parent/'three/geo.py').read_text()
    e=dict(J=J)
    exec('if True:\n'+v[v.index('    s=(J/'):v.index("    (t/'g.cpp')")],e)
    s=e["s"].replace("15","17")
    extra=(D.parent/'three/extend.cpp').read_text()
    for a,b in [('15','17'),('j<6','j<7'),('m-6+j','m-7+j'),('j==5?','j==6?')]:extra=edit(extra,a,b)
    cc(t,'ext',s+extra)
    s=(J/'phase81/axis/upper.cpp').read_text()
    cc(t,'u',s)
    cc(t,'l',edit(s,'deg[x]==4||deg[y]==4','deg[x]>=3||deg[y]>=3'))
def run(t):
    st=cpu();make(t)
    out=[];words=set()
    for n in (7,8):
        for a in range(0,55,2):
            small=a<=2*n+8
            m,b=(n,a)if small else(17-n,54-a)
            raw=sp.check_output([t/('l'if small else'u'),str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
            if not raw:continue
            p=sp.run([t/'ext',str(n),str(a),str(int(small))],input=raw,check=True,capture_output=True)
            row=[n,a,m,raw.count(b'\n'),*map(int,p.stderr.split()),sha(raw),sha(p.stdout)]
            assert row[6]==p.stdout.count(b'\n')
            out.append(row);words.update(p.stdout.splitlines(True))
            print(row[:7],len(words),cpu()-st,flush=True)
    x=b''.join(sorted(words));(t/'words').write_bytes(x)
    rep('geo',[out,len(words),sha(x)],st)
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True);run(t)

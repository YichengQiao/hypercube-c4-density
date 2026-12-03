"""D=55, distance 15, minimum crossing three and no vertical edit."""
import subprocess as sp,time,resource,hashlib,json,sys
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+u.ru_utime+u.ru_stime
def work(t,record):
    start=cpu()
    s=(J/'phase81/five/gauge.cpp').read_text().replace('53','55').replace('106','110')
    s=s[:s.index('int main()')]+'long N=0,G=0;unordered_set<string> signatures;\nvoid inspect(int(&w)[15]){\n'+s[s.index('  int st['):]
    s=s[:s.index('       if(delta==0)')]+s[s.index('       if(h<3'):]
    s=s[:s.index(' cerr<<N')]
    s=s.replace('second)continue;', 'second)return;').replace('if(!rec(rec,0,0,0))continue;', 'if(!rec(rec,0,0,0))return;')
    s=s.replace('assert(faces.size()==55);','assert(faces.size()==55 && dir[7]==3);if(*min_element(dir,dir+8)<3)return;')
    (t/'g.cpp').write_text(s+(D/'extend.cpp').read_text())
    for k,path in [('u',J/'phase81/axis/upper.cpp'),('l',J/'phase81/five/small.cpp'),('g',t/'g.cpp')]:
        sp.run(['g++','-std=c++20','-O3','-march=native','-I',str(D),str(path),'-o',str(t/k)],check=True)
    out={};tr={}
    for n in [6,7]:
        for a in range(18,35,2):
            st=cpu()
            root=int(a<=(20 if n==6 else 24))
            m,b=(n,a) if root else (15-n,52-a)
            raw=sp.check_output([t/('l' if root else 'u'),str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
            k=f'w{n}_{a}'
            with (t/k).open('wb')as f:
                v=sp.run([t/'g',str(n),str(a),str(root)],input=raw,stdout=f,stderr=sp.PIPE,check=True)
            trace=list(map(int,v.stderr.split()));q=(t/k).read_bytes()
            assert trace[-1]==q.count(b'\n')
            out[k]=[trace[-1],hashlib.sha256(q).hexdigest(),root]
            tr[k]=[raw.count(b'\n'),*trace]
            print(k,tr[k],cpu()-st,flush=True)
    rec=dict(data=out,counts=tr)
    f=D/'geo.json'
    if record:f.write_text(json.dumps(dict(cpu=cpu()-start,**rec),indent=1)+'\n')
    else:assert all(json.loads(f.read_bytes())[k]==a for k,a in rec.items())
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True)
    work(t,'--record'in sys.argv)

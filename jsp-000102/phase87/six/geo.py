"""D=57, distance 15, minimum crossing five, split 6+9 and no vertical edit."""
import subprocess as sp,time,resource,hashlib,json,sys
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+u.ru_utime+u.ru_stime
def work(t,record):
    start=cpu()
    s=(J/'phase81/five/gauge.cpp').read_text().replace('53','57').replace('106','114')
    s=s[:s.index('int main()')]+'long N=0,G=0;unordered_set<string> signatures;\nvoid inspect(int(&w)[15]){\n'+s[s.index('  int st['):]
    s=s[:s.index(' cerr<<N')]
    s=s.replace('second)continue;', 'second)return;').replace('if(!rec(rec,0,0,0))continue;', 'if(!rec(rec,0,0,0))return;')
    s=s.replace('assert(faces.size()==57);','assert(faces.size()==57 && dir[7]==5);for(int e:w)if(hit[e]==7)return;if(*min_element(dir,dir+8)<5)return;for(int i=0;i<8;i++)if(dir[i]<15){int n[2]={};for(int e:w)if(e%8!=i)n[e/8>>i&1]++;if(2*min(n[0],n[1])+dir[i]<15 || (dir[i]==5&&min(n[0],n[1])==5))return;if(dir[i]==5&&n[0]+n[1]==15&&((n[0]==6&&52-side[i]<52-side[7])||(n[1]==6&&side[i]<52-side[7])))return;}')
    (t/'g.cpp').write_text(s+(D/'extend.cpp').read_text())
    for k,path in [('u',J/'phase81/axis/upper.cpp'),('l',J/'phase81/five/small.cpp'),('g',t/'g.cpp')]:
        sp.run(['g++','-std=c++20','-O3','-march=native','-I',str(D),str(path),'-o',str(t/k)],check=True)
    out={};tr={}
    for n in [6]:
        for a in range(34,17,-2):
            st=cpu()
            root=0
            m,b=(n,a) if root else (15-n,52-a)
            raw=sp.check_output([t/('l' if root else 'u'),str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
            k=f'w{n}_{a}'
            with (t/k).open('wb')as f:
                v=sp.run([t/'g',str(n),str(a),str(int('--quick' in sys.argv))],input=raw,stdout=f,stderr=sp.PIPE,check=True)
            trace=list(map(int,v.stderr.split()));q=(t/k).read_bytes()
            assert trace[-1]==q.count(b'\n')
            out[k]=[trace[-1],hashlib.sha256(q).hexdigest(),root]
            tr[k]=[raw.count(b'\n'),*trace]
            print(k,tr[k],cpu()-st,flush=True)
    rec=dict(data=out,counts=tr)
    f=D/('quick.json' if '--quick'in sys.argv else 'geo.json')
    if record:f.write_text(json.dumps(dict(cpu=cpu()-start,**rec),indent=1)+'\n')
    else:assert all(json.loads(f.read_bytes())[k]==a for k,a in rec.items())
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True)
    work(t,'--record'in sys.argv)

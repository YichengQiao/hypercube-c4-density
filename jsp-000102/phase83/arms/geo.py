"""55 defects, 15 edits, minimum crossing 5 and a positive preferred column."""
import json,time,resource,subprocess as sp,hashlib,sys
from pathlib import Path
P=Path(__file__).resolve().parent;J=P.parents[1]
D=P
def sha(b):return hashlib.sha256(b).hexdigest()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def cc(src,out):sp.run(['g++','-O3','-march=native','-std=c++20','-I',P,src,'-o',out],check=True)
def build(t):
    s=(J/'phase81/five/gauge.cpp').read_text().replace('53','55').replace('106','110')
    s=s[:s.index('int main()')]+'long N=0,G=0;unordered_set<string> signatures;\nvoid inspect(int(&w)[15]){\n'+s[s.index('  int st['):]
    s=s[:s.index('       if(delta==0)')]+s[s.index('       if(h<3'):]
    s=s[:s.index(' cerr<<N')]
    s=s.replace('second)continue;', 'second)return;').replace('if(!rec(rec,0,0,0))continue;', 'if(!rec(rec,0,0,0))return;')
    s=s.replace('assert(faces.size()==55);','assert(faces.size()==55 && dir[7]==5);')
    (t/'g.cpp').write_text(s+(P/'join.cpp').read_text())
    cc(t/'g.cpp',t/'join')
    cc(J/'phase81/axis/upper.cpp',t/'upper')
    cc(J/'phase81/five/small.cpp',t/'small')
def rows():
    for z,n in [(3,6),(2,6),(1,7),(1,6)]:
        m=15-n-z
        for a in range(10,41,2):
            b=50-a
            if a>6*n or b>6*m or (n==m and a>b):continue
            root=a<=(24 if n==m else 20)
            yield (z,n,a,n if root else m,a if root else b)
def group(t,row):
    z,n,a,m,b=row;k=f'w{z}_{n}_{a}';s=cpu()
    raw=sp.check_output([t/('small' if m==6 else 'upper'),str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
    with (t/k).open('wb')as out:
        r=sp.run([t/'join',str(z),str(m),str(50-b)],input=raw,stdout=out,stderr=sp.PIPE,check=True)
    joined=(t/k).read_bytes()
    info=list(map(int,r.stderr.split()))
    assert info[-1]==joined.count(b'\n')
    out=[len(raw.splitlines()),*info]
    print(k,out,cpu()-s,flush=True)
    return k,[info[-1],sha(joined),m],out
def geometry(t,record=False):
    t.mkdir(exist_ok=True,parents=True);st=cpu();build(t)
    data={};stats={}
    for row in rows():
        k,q,r=group(t,row)
        data[k]=q;stats[k]=r
    rep=dict(data=data,counts=stats,cpu=cpu()-st)
    f=P/'geo.json'
    if record:f.write_text(json.dumps(rep,indent=1)+'\n')
    else:assert all(json.loads(f.read_bytes())[k]==rep[k]for k in ('counts','data'))
if __name__=='__main__':
    if not __debug__:raise ValueError('no -O')
    geometry(Path(sys.argv[1]).resolve(),'--record'in sys.argv)


"""Anchor the smaller catalogue. D=55 minimum seven, no vertical edit."""
from pathlib import Path
import sys,json,subprocess as sp,hashlib,resource,time
if not __debug__:raise SystemExit
D=Path(__file__).resolve().parent
J=D.parents[1]
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return u.ru_utime+u.ru_stime+time.process_time()
def make(t):
    env={'J':J}
    txt=(D.parent/'flat/geo.py').read_text()
    exec('if True:\n'+txt[txt.index('    s=(J/'):txt.index("    (t/'g.cpp')")],env)
    src=env['s']
    a=(J/'phase81/five/last.cpp').read_text()
    a=a[a.index('#include <fstream>'):].replace('106','110').replace('long num','long nb=0,num')
    a=a.replace('while(cin>>b[0]){','while(cin>>b[0]){++nb;')
    a=a.replace('L[k]<=9','L[k]<=13').replace('if(2*min(w0,w1)+L[k]<15)return;',"""if(2*min(w0,w1)+L[k]<15)return;
     if(L[k]==7 && (min(w0,w1)==4 || (w0+w1==15&&min(w0,w1)==5)))return;""")
    a=a.replace('++pass; words.insert(canonical(w));',"""++pass;
      int arr[15];copy(w.begin(),w.end(),arr);inspect(arr);""")
    a=a.replace('<<words.size()', '<<G<<" "<<signatures.size()<<" "<<nb')
    (t/'join.cpp').write_text(src+a)
    sp.run(['g++','-march=native','-O3','-std=c++20','-I',D,t/'join.cpp','-o',t/'join'],check=True)
def run(t,record):
    st=cpu()
    make(t)
    sp.run(['g++','-march=native','-O3','-std=c++20',J/'phase81/axis/upper.cpp','-o',t/'u'],check=True)
    data={};traces={}
    def bank(m,d):
        p=t/f'b{m}_{d}'
        with p.open('wb')as f:sp.run([t/'u',str(m),str(3*m-d//2)],stdout=f,stderr=sp.DEVNULL,check=True)
        return p
    for n in (6,7):
        for a in range(18,31,2):
            # No need for the lower-shore list if the other is empty.
            h=bank(15-n,48-a)
            k=f'w{n}_{a}';g=t/k
            if h.stat().st_size:
                q=bank(n,a)
                q,h=sorted((q,h),key=lambda f:f.stat().st_size)
                with h.open('rb')as r,g.open('wb') as f:
                    z=sp.run([t/'join','0',q.stem.split('_')[0][1:],q,'7'],stdin=r,check=True,stderr=sp.PIPE,stdout=f)
                traces[k]=z.stderr.decode().splitlines()
            else:g.write_bytes(b'');traces[k]=[]
            b=g.read_bytes()
            data[k]=[b.count(b'\n'),hashlib.sha256(b).hexdigest(),0]
            print(k,data[k][0],round(cpu()-st,3),flush=True)
    report=dict(data=data,traces=traces)
    f=D/'geo.json'
    if record:f.write_text(json.dumps(dict(**report,cpu=cpu()-st),indent=1)+'\n')
    else:assert all(json.loads(f.read_bytes())[k]==v for k,v in report.items())
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True)
    run(t,'--record'in sys.argv)

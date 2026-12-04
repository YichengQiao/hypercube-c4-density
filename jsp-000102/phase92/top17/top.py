from pathlib import Path
import sys
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'flat17'))
from zero import *
def sha(x):return hashlib.sha256(x).hexdigest()
def load():return json.load(pr.gzip.open(P/'results.gz'))
def geometry(t):
    t.mkdir(exist_ok=True);make(t)
    tab=[];words=[]
    for a in range(26,37,2):
        raw=sp.check_output([t/'u','11',str(6+a//2)],stderr=sp.DEVNULL)
        p=sp.run([t/'g','6',str(a),'0'],input=raw,capture_output=True,check=True)
        q=[row[2:]for row in p.stdout.splitlines(True)]
        tab.append([a,len(raw.splitlines()),len(q),sha(p.stdout)]);words+=q
    src=(J/'phase82/mid/key.cpp').read_text().replace('55>','59>').replace('==55)','==59)').replace('../radius/','../../phase82/radius/')
    (t/'next.cpp').write_text(src)
    sp.run(['g++','-march=native','-O3','-std=c++20','-I',P,t/'next.cpp','-o',t/'key'],check=True)
    v=sp.check_output([t/'key'],input=b''.join(b'5 17 '+x for x in words))
    z=sorted(set(map(int,v.split())))
    w=[list(map(int,words[i].split()))for i in z]
    print('words',len(words),len(w),flush=True)
    return dict(table=tab,key=sha(v),reps=sha(b''.join(words[i]for i in z))),w
def go(t):
    st=cpu()
    g,w=geometry(t);ids=list(range(len(w)));pr.prep(t)
    times=[cpu()-st];r=[]
    for c in [[58000,19,1,4],[700000,21,1,304],[4000000,23,1,0],[21000000,24,1,102]]:
        ss=cpu();x=pr.run(t,w,ids,c);r.append(x);ids=x[-1]
        times.append(cpu()-ss)
        print(c,len(ids),times[-1],flush=True)
        pr.store(P/'results.gz',dict(geometry=g,rounds=r,times=times,left=[w[i]for i in ids]))
        if not ids:break
if __name__=='__main__':
    assert __debug__
    go(Path(sys.argv[1]))

"""Check every literal distinct shape from geo.py. Join the tables by a physical syndrome quotient."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess as sp,resource,hashlib,sys,json,time
import geo
D=geo.D
B=D.parents[1]/'phase80/connected'
sys.path.insert(0,str(B))
import field
def sha(s):return hashlib.sha256(s).hexdigest()
def work(t,record,workers):
    start=geo.cpu();wall=time.monotonic()
    sp.run(['g++','-std=c++20','-O3','-march=native',str(B/'mark.cpp'),'-o',str(t/'mark')],check=True)
    assert 'assert(defects==53)'in field.src
    (t/'field.cpp').write_text(field.src.replace('assert(defects==53)','assert(defects==57)'))
    sp.run(['g++','-std=c++20','-O3','-march=native',str(t/'field.cpp'),'-o',str(t/'field')],check=True)
    allwords=set()
    for k,(n,h,_) in json.loads((D/'geo.json').read_bytes())['data'].items():
        if not k.startswith('w'):continue
        raw=(t/k).read_bytes()
        assert len(raw.splitlines())==n and sha(raw)==h
        allwords.update(raw.splitlines())
    raw=b'\n'.join(sorted(allwords))+b'\n';del allwords
    base=(D.parents[1]/'phase81/five/gauge.cpp').read_text().replace('53','57').replace('106','114')
    base=base[:base.index('       if(delta==0)')]+base[base.index('       if(h<3'):]
    (t/'join.cpp').write_text(base)
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',str(D),str(t/'join.cpp'),'-o',str(t/'join')],check=True)
    r=sp.run([str(t/'join')],check=True,input=raw,capture_output=True)
    words=r.stdout.splitlines()
    a,b,z=map(int,r.stderr.split())
    assert z==len(words)and a==b==raw.count(b'\n')
    (t/'all.txt').write_bytes(r.stdout)
    del raw,r
    print(len(words),flush=True)
    def solve(x):
        w=words[x:x+4000]
        data=b'\n'.join(w)+b'\n'
        def run(cmd,b):
            return sp.run(cmd,input=b,check=True,capture_output=True)
        p=run([t/'mark'],data)
        N,K=map(int,p.stderr.split())
        assert N==len(w)
        ar=p.stdout.splitlines()
        active=[(int(i),int(n))for i,n,_ in (e.split(b' ',2)for e in ar)]
        assert K==sum(n for i,n in active)
        assert sorted(set(i for i,n in active))==[i for i,n in active]
        for e,(i,n)in zip(ar,active):
            v=e.split(b' ',17)
            assert n>0 and w[i].split()==v[2:17] and v[17].count(b' ')+1==n
        q=run([t/'field','1','24'],p.stdout)
        rows=[list(map(int,r.split()))for r in q.stdout.splitlines()]
        assert active==[(r[0],r[1])for r in rows]
        tail=[[i,*m]for i,n,c,*m in rows if m]
        obj=dict(start=x,words=N,masks=K,active=len(ar),nodes=sum(r[2]for r in rows),
                 hashes=[sha(r)for r in [data,p.stdout,q.stdout]],tail=tail)
        if tail:
            deep=b''.join(str(i).encode()+b' '+str(len(m)).encode()+b' '+w[i].strip()
                     +b' '+b' '.join(str(u).encode()for u in m)+b'\n'for i,*m in tail)
            out=run([t/'field','1','40'],deep)
            z=[list(map(int,r.split()))for r in out.stdout.splitlines()]
            assert [(i,len(m))for i,*m in tail]==[(r[0],r[1])for r in z]
            obj['deep']=z
        print(x,N,K,len(tail),flush=True)
        (t/f'log{x}.json').write_text(json.dumps(obj))
        return obj
    with ThreadPoolExecutor(workers)as pool:
        rows=list(pool.map(solve,range(0,len(words),4000)))
    f=D/'field.json'
    rep=dict(rows=rows,cpu_s=geo.cpu()-start,wall_s=time.monotonic()-wall,
          peak_kib=max(resource.getrusage(v).ru_maxrss for v in [resource.RUSAGE_CHILDREN,resource.RUSAGE_SELF]))
    if record:f.write_text(json.dumps(rep,indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['rows']==rows
    assert all(len(p)==3 for r in rows for p in r.get('deep',[]))
    print(rep['cpu_s'],rep['wall_s'])
if __name__=='__main__':
    if not __debug__:raise ValueError
    work(Path(sys.argv[1]).resolve(),'--record'in sys.argv,2 if '--two'in sys.argv else 1)

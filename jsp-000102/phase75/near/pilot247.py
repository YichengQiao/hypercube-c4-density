"""Cost of two extremal 128+132 prism branches at 247 and minimum 38."""
from domain75 import *
import tempfile,subprocess
sys.path.insert(0,str(J/'phase74/marked128'))
from cores import script
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def setup():
    vs=[volume(graph(j))for j in (132,131)]
    qs={tuple(sorted(r[:5]))for a in vs[0] for b in vs[1] if a[5]+b[5]==47
        for r in [[85-x-y for x,y in zip(a,b)]]if min(r)==38}
    return qs,vs
def modify(k):
    assert k in [4,5]
    return script().replace('popcount(h)==6','popcount(h)=='+str(k)).replace('102',str(96+k)).replace('k=63;k<1ull','k='+str(2**k-1)+';k<1ull').replace('906192',str(math.comb(32,k)))
def run(o):
    start=cpu();qs,vs=setup()
    print(len(qs),sorted(qs),flush=True)
    ck=[]
    for k in [4,5]:
       sup=[a for a in vs[0] if a[5]==19+k]
       choices={tuple(sorted(u-v for u,v in zip(a,b))) for a in qs for b in sup}
       data=modify(k);p=o/f'k{k}.bin'
       with tempfile.TemporaryDirectory()as d:
           exe=Path(d)/'foo'
           subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-o',exe],input=data.encode(),check=True)
           with p.open('wb')as f:
               r=subprocess.run([exe],input=pack(sorted(choices)),stdout=f,stderr=subprocess.PIPE,timeout=20,check=True)
       rows=[list(map(int,v.split()))for v in r.stderr.splitlines()]
       trials=sum(sum(vs[0][a] for a in sup if tuple(sorted(x+y for x,y in zip(a,b[:5])))in qs)*b[-2]for b in rows)
       assert all(not b[5]for b in rows)
       ck.append(dict(k=k,stats=rows,trials=trials,sha=sha(p.read_bytes())))
       print(ck[-1],flush=True)
    info=dict(checked=ck,cpu_s=cpu()-start)
    f=N/'pilot247.json'
    if '--record'in sys.argv:f.write_text(json.dumps(info,indent=1)+'\n')
    assert read(f)['checked']==ck
if __name__=='__main__':run(Path(sys.argv[1]))

"""Compare all twenty conditional-price charts to real square-free 296-edge opposite layers."""
from tables import *
sys.path.insert(0,str(P.parent/'extend302'))
from pairs import sources,describe,glue,relocate,compile
from itertools import permutations
import resource,subprocess,tempfile,time

def data():
    rows=tables();F,_,partners=sources()
    holes=[sum(1<<x for x in range(64) if (x,x+64) not in g) for g in partners]
    assert all(h.bit_count()==14 for h in holes)
    return rows,F,partners,holes

def run(record):
    wt=time.monotonic();c=time.process_time();charts,F,R,holes=data()
    text=[]
    for root in charts:
        for req,cells in root:
            text.append(str(req));text.extend(str(m)+' '+' '.join(map(str,t)) for m,bits,t in cells)
    text.append(str(len(holes)));text.extend(map(str,holes))
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'test';compile(P/'controls.cpp',exe)
        out=subprocess.run([exe],input='\n'.join(text).encode(),capture_output=True,check=True)
    assert int(out.stderr)==len(holes)*36*64
    pp=[a+b+(6,) for a in permutations(range(3)) for b in permutations(range(3,6))]
    rows=[]
    for i,s in enumerate(out.stdout.splitlines()):
        j,gap,idx,p,tr,h=map(int,s.split())
        assert j==i
        H=relocate(R[idx],pp[p],tr);actual=sum(1<<x for x in range(64) if (x,x+64) not in H)
        assert actual==h and h.bit_count()==14
        slack=raw_scores(charts[i],h);stat=describe(H,7)
        assert min(slack)==gap and stat['directions']==[43]*3+[39]*3+[50] and not stat['squares'][4]
        G,m=glue(F[i],H);g8=describe(G,8);assert not g8['squares'][4] and min(slack)>=128-m-85
        periods=[v for v in range(1,64) if all((h>>x^h>>(x^v))&1==0 for x in range(64))]
        rows.append(dict(root=i,holes=hex(h),gap=gap,scores=slack,uniform_cap=cap(charts[i]),partner=idx,permutation=pp[p],
                         translation=tr,periods=periods,matching=m,legal_connectors=128-m,Q7=stat,Q8=g8))
    f=P/'real.json';checked=json.loads(json.dumps(dict(placements=len(holes)*36*64,rows=rows)))
    c2=resource.getrusage(resource.RUSAGE_CHILDREN)
    if record:f.write_text(json.dumps(dict(checked=checked,cost=dict(cpu_seconds=round(time.process_time()-c+c2.ru_utime+c2.ru_stime,3),
                    wall_seconds=round(time.monotonic()-wt,3),peak_kib=max(c2.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))),indent=1)+'\n')
    else:assert checked==json.loads(f.read_bytes())['checked']
    print([(r['root'],r['gap'],r['uniform_cap'],r['legal_connectors']) for r in rows],flush=True)
if __name__=='__main__':run('--record' in sys.argv)

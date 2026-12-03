"""Optional bounded construction of a physical 466 parity-star control."""
import argparse,json,time
from itertools import combinations
from pathlib import Path
HERE=Path(__file__).resolve().parent
def run(limit,target):
    from pysat.solvers import Glucose4
    from pysat.card import CardEnc,EncType
    R=[0,15,243]
    X=[x for x in range(256) if not x.bit_count()%2]
    def var(x,i):return 8*(x//2)+i+1
    cn=[]
    for x in X:
        m=[var(x,i) for i in range(8)]
        if x in R:cn.extend([[v] for v in m])
        else:
            cn.extend([list(r) for r in combinations(m,4)])
            cn.extend([[-u for u in r] for r in combinations(m,7)])
        for i,j in combinations(range(8),2):
            y=x^1<<i^1<<j
            if x<y:cn.append([-var(x,i),-var(x,j),-var(y,i),-var(y,j)])
    ref=json.loads((HERE.parents[2]/'verification/q8_odd_square_682.json').read_bytes())['edges']
    old={var(y if x.bit_count()%2 else x,(x^y).bit_length()-1) for x,y in ref}
    if target:
        qs=[];top=1024
        for x in X:
            if x in R:continue
            top+=1;v=top;qs.append(v)
            for ns in combinations([var(x,i) for i in range(8)],3):cn.append([-v,*ns])
        cn+=CardEnc.atleast(qs,target-649,top_id=top,encoding=EncType.seqcounter).clauses
    with Glucose4(bootstrap_with=cn) as s:
        s.set_phases([v if v in old else -v for v in range(1,1025)]);s.conf_budget(limit)
        tic=time.process_time();ans=s.solve_limited();cpu=round(time.process_time()-tic,3)
        print('decided',ans,'conflicts',s.accum_stats()['conflicts'],'cpu',cpu)
        if ans:
            yes=set(s.get_model());rows=[[x,x^1<<i] for x in X for i in range(8) if var(x,i) in yes]
            print('edges',len(rows));f=HERE/'positive.json'
            if not f.is_file() or len(json.loads(f.read_bytes())['edges'])<len(rows):
                f.write_text(json.dumps(dict(edges=rows,conflicts=s.accum_stats()['conflicts'],cpu_s=cpu),separators=(',',':'))+'\n')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int,default=15000);ap.add_argument('--target',type=int,default=0)
    a=ap.parse_args();run(a.limit,a.target)

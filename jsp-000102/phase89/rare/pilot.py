from pathlib import Path
import sys,time,json,itertools,gzip,hashlib
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
D=Path(__file__).resolve().parent
def edge(v,k):return 1+8*(v&~(1<<k))+k
def slot(v,k):return (v&((1<<k)-1))+(v>>(1+k)<<k)
def sq(v,i,j):return [edge(v,i),edge(v^(1<<j),i),edge(v,j),edge(v^(1<<i),j)]
def model(z):
    cs=[];t=2048
    def cap(l,k,enc=1):
        nonlocal t
        p=CardEnc.atmost(l,k,t,encoding=enc);t=max(t,p.nv);cs.extend(p.clauses)
    def atleast(l,k):cap([-x for x in l],len(l)-k,6)
    def fresh():
        nonlocal t
        t+=1;return t
    for v in range(64):
        for o,a in [(64,'high'),(128,'far_low'),(192,'far_high')]:
            for i in range(6):
                if not (v>>i&1):
                    x=edge(v+o,i);cs.append([x if z[a][i]>>slot(v,i)&1 else -x])
        x=edge(v+128,6);cs.append([x if z['far_join']>>v&1 else -x])
    for i,j in itertools.combinations(range(8),2):
        for v in range(256):
            if not (v&(1<<i|1<<j)):cs.append([-x for x in sq(v,i,j)])
    for i,k in enumerate([20,20,20,21,20,26,38,85]):
        l=[edge(v,i)for v in range(128 if i==7 else 64)if not v>>i&1]
        atleast(l,k)
        if i>=5:continue
        fee=[]
        for v in range(32):
            if v>>i&1:continue
            f=sq(v,i,5);w=fresh();fee.append(w)
            for a,b in itertools.combinations(f,2):cs.append([w,a,b])
        cap(fee,22-k)
    def matching():
        mate={}
        def walk(v,seen):
            for i in range(6):
                if not ((z['high'][i]&z['far_high'][i]) >>slot(v,i)&1):continue
                u=v^(1<<i)
                if u in seen:continue
                seen.add(u)
                if u not in mate or walk(mate[u],seen):
                    mate[u]=v;return True
            return False
        return sum(walk(v,set())for v in range(64)if not v.bit_count()%2)
    assert matching()>=z['high_fee']
    atleast([edge(v,7)for v in range(64)],21+z['high_fee'])
    return t,cs
def main():
    Z=json.loads((D.parent/'facet/rare8.json').read_bytes());results=[]
    for i,z in enumerate(Z):
        t,c=model(z)
        tm=time.process_time()
        with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
            s.conf_budget(15000)
            q=s.solve_limited()
            b=None
            if q is True:(D/'witness.json').write_text(json.dumps(s.get_model()))
            if q is False:
                proof=('\n'.join(s.get_proof())+'\n').encode()
                b=len(proof)
                (D/f'{i}.drat.gz').write_bytes(gzip.compress(proof))
            results.append([i,z['group'],q,t,len(c),time.process_time()-tm,b])
            print(results[-1],flush=True)
    (D/'trial.json').write_text(json.dumps(results,indent=1)+'\n')
if __name__=='__main__':main()

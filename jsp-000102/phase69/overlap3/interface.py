"""A complete fixed-high test, keeping the three low holes and both low sheets variable."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,gzip,hashlib,json,resource,subprocess,tempfile,time,sys

D=Path(__file__).resolve().parent
J=D.parents[1]
src=J/'phase64/census/atlas132.json.gz'
sys.path.insert(0,str(D.parent/'quarter'))
from graphs import atlas

def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_stime+r.ru_utime
def sha(x):return hashlib.sha256(x).hexdigest()
def roots():
    high=json.loads(gzip.decompress(src.read_bytes()))['graphs']
    return [(i,j,atlas(g,j)) for i,g in enumerate(high) for j in range(6) if g[j].bit_count()==23]
def edges(n):
    return [(x,x+(1<<i)) for i in range(n) for x in range(1<<n) if not x>>i&1]
def squares(n):
    for i,j in combinations(range(n),2):
        a,b=1<<i,1<<j
        for x in range(1<<n):
            if not x&(a|b):yield ((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b))

class CNF:
    def __init__(self):
        self.n=0;self.cs=[]
    def fresh(self):
        self.n+=1;return self.n
    def block(self,k):
        return [self.fresh() for _ in range(k)]
    def atleast(self,literals,limit):
        # Output h is true iff at least h+1 inputs are true.
        states=[]
        for x in literals:
            previous=states;states=self.block(min(len(previous)+1,limit))
            for j,y in enumerate(states):
                p=previous[j:j+1];q=previous[j-1:j] if j else []
                if p:self.cs.append([-p[0],y])
                self.cs.append([-x,y]+[-a for a in q])
                self.cs.append([-y,x]+p)
                if q:self.cs.append([-y]+p+q)
        return states
    def raw(self):
        return (f'p cnf {self.n} {len(self.cs)}\n'+''.join(' '.join(map(str,a))+' 0\n' for a in self.cs)).encode()

def formula(high, crossing):
    c=CNF()
    hole=c.block(32);absent=c.block(64)
    e={xy:c.fresh() for xy in edges(6) if xy[1]-xy[0]!=32}
    hh=c.atleast(hole,4);c.cs.extend(([hh[2]],[-hh[3]]))
    for x,y in combinations(range(32),2):
        if (x^y).bit_count()<=2:c.cs.append([-hole[x],-hole[y]])
    for x,y in edges(5):
        a,b=e[x,y],e[x+32,y+32]
        c.cs.extend(([a,b],[-a,-b,hole[x],hole[y]]))
        for v in (x,y):c.cs.extend(([-hole[v],a],[-hole[v],b]))
    for f in squares(5):
        for shift in (0,32):c.cs.append([-e[x+shift,y+shift] for x,y in f])
    for (x,y),bit in e.items():
        if (x,y) in high:c.cs.append([-bit,absent[x],absent[y]])
    cost=[]
    for x in range(32):
        signs=[hole[x],absent[x],absent[x+32]]
        if (x,x+32) in high:
            c.cs.append(signs)
            cost.extend(c.atleast(signs,3)[1:])
        else:cost.extend(signs)
    budget=64-crossing+3-23
    assert budget>=0
    c.cs.append([-c.atleast(cost,budget+1)[budget]])
    return c,hole,absent,e

def check(high,low,join,crossing):
    l=set(map(tuple,low));assert len(l)==len(low) and l<=set(edges(6))
    assert len(high)==132 and sum(y-x==32 for x,y in high)==23
    assert len(l)==124 and sum(y-x==32 for x,y in l)==29
    assert len(join)==len(set(join)) and len(join)>=crossing and set(join)<=set(range(64))
    g=l|{(x+64,y+64) for x,y in high}|{(x,x+64) for x in join}
    assert not any(set(f)<=g for f in squares(7))
    assert all(sum(y-x==1<<i for x,y in l)==19 for i in range(5))
    return [sum(y-x==1<<i for x,y in g) for i in range(7)]

def main():
    a=argparse.ArgumentParser();a.add_argument('--record',action='store_true');a.add_argument('--max',type=int,default=129)
    a.add_argument('--crossing',type=int,default=42);a.add_argument('--budget',type=int,default=700)
    a.add_argument('--no-stop',action='store_true');a.add_argument('--special',action='store_true');args=a.parse_args()
    name=f'cross-{args.crossing}-{args.max}-{args.budget}'+('-special' if args.special else '');f=D/(name+'.json.gz')
    t=cpu();rs=roots();assert len(rs)==129
    old={} if args.record else json.loads(gzip.decompress(f.read_bytes()))['checked']
    if args.record:from pysat.solvers import Solver
    records=[]
    with tempfile.TemporaryDirectory() as td:
        w=Path(td);subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',w/'checker'],check=True,capture_output=True)
        for num,(i,j,high) in enumerate(rs[:args.max]):
            cnf,h,d,e=formula(high,args.crossing)
            if args.special:
                isolated=[x for x in range(32) if not any(all(tuple(sorted((x+t,(x^(1<<z))+t))) in high for t in (0,32)) for z in range(5))]
                if not isolated:continue
                assert len(isolated)==1
                cnf.cs.append([h[isolated[0]]])
            raw=cnf.raw()
            if args.record:
                with Solver(name='cadical195',bootstrap_with=cnf.cs,with_proof=True) as solver:
                    solver.conf_budget(args.budget);v=solver.solve_limited()
                    if v is True:
                        model=set(solver.get_model())
                        low=sorted([[x,y] for (x,y),z in e.items() if z in model]+[[x,x+32] for x in range(32) if h[x] not in model])
                        join=[x for x in range(64) if d[x] not in model]
                        ev=dict(low=low,crossings=join)
                    elif v is False:ev=('\n'.join(solver.get_proof())+'\n').encode().hex()
                    else:ev=None
            else:x=old['cases'][len(records)];v=x['answer'];ev=x['evidence']
            row=dict(id=num,atlas_id=i,axis=j,answer=v,evidence=ev,sha=sha(raw))
            if v is False:
                (w/'f').write_bytes(raw);(w/'p').write_bytes(bytes.fromhex(ev))
                task=subprocess.run([w/'checker','f','p','-C'],cwd=w,check=True,capture_output=True)
                assert b's VERIFIED' in task.stdout
            if v is True:row['counts']=check(high,ev['low'],ev['crossings'],args.crossing)
            records.append(row)
            if v is True and not args.no_stop:break
    data=dict(input_sha=sha(src.read_bytes()),cases=records)
    ct=round(cpu()-t,3)
    if args.record:f.write_bytes(gzip.compress(json.dumps(dict(checked=data,cpu_s=ct),separators=(',',':')).encode(),mtime=0))
    else:assert data==old
    print(Counter(str(r['answer']) for r in records),[r.get('counts') for r in records if r['answer']],ct,f.stat().st_size)
if __name__=='__main__':main()

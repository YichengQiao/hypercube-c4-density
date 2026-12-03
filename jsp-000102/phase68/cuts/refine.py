"""Refine the only possible split of nine holes on two Q5 prisms (4+5)."""
import argparse, collections, gzip, hashlib, itertools, json, sys, time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path.insert(0,str(J/'phase63/nextfaces'))
from slots import formula, check, dimacs
from pysat.solvers import Solver

def images(m):
    pts=[v for v in range(32) if m>>v&1]
    for p in itertools.permutations(range(5)):
        v=[sum((x>>i&1)<<j for i,j in enumerate(p)) for x in pts]
        for t in v:yield sum(1<<(y^t) for y in v)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--record',action='store_true')
    args=parser.parse_args();start=time.process_time()
    table=list(map(int,(J/'phase63/transfer/caps.txt').read_text().splitlines()[-1].split()))
    geom=[[(x>>i&1,(x & ((1<<i)-1)) + ((x>>(i+1))<<i)) for x in range(32)] for i in range(5)]
    rows=[]
    for k,target in [(4,99),(5,101)]:
        seen=set()
        for pts in itertools.combinations(range(1,32),k-1):
            vs=(0,)+pts
            key=sum(1<<x for x in vs)
            if key in seen:continue
            orbit=set(images(key));seen.update(orbit)
            m=min(orbit)
            cut=0
            for line in geom:
                masks=[0,0]
                for x in range(32):
                    if m>>x&1:
                        b,t=line[x];masks[b]|=1<<t
                cut+=sum(table[t] for t in masks)
            price=min(112,100+k,80+5*k,cut//4)
            if price<target:continue
            bounds=[]
            for u in range(price,target-1,-1):
                n,clauses,edges=formula(m,u)
                with Solver(name='cadical195',bootstrap_with=clauses,with_proof=True) as s:
                    s.conf_budget(40000);status=s.solve_limited()
                    row=dict(k=u,status=status,hash=hashlib.sha256(dimacs(n,clauses)).hexdigest())
                    if status is True:
                        model=set(s.get_model())
                        boards=[sum(1<<i for i in range(80) if (i+1+80*l) in model) for l in range(2)]
                        check(boards,m,u);row['boards']=list(map(hex,boards))
                    elif status is False:
                        proof=('\n'.join(s.get_proof())+'\n').encode()
                        f=D/f'{m:08x}-{u}.drat.gz'
                        if args.record:f.write_bytes(gzip.compress(proof,mtime=0))
                        assert gzip.decompress(f.read_bytes())==proof
                        row['proof']=f.name
                    bounds.append(row)
                    if status is not False:break
            rows.append(dict(holes=k,mask=hex(m),estimate=price,anchored_labels=len(orbit),attempts=bounds))
    doc=dict(rows=rows)
    if args.record:(D/'refined.json').write_text(json.dumps(dict(checked=doc,cpu_s=time.process_time()-start),indent=1)+'\n')
    else:assert json.loads((D/'refined.json').read_bytes())['checked']==doc
    for row in rows:print(row['holes'],row['mask'],[(r['k'],r['status']) for r in row['attempts']])
    print('cpu',time.process_time()-start)
if __name__=='__main__':main()

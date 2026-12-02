"""Check existential projections against translated downsets, independently of the selector encoding."""
from itertools import combinations
import json
from pathlib import Path
import sys
import time
from encode import HERE, make, suffix

try:
    from pysat.solvers import Glucose4
except ImportError:
    sys.path.insert(0, str(HERE.parents[2]/'proof'/'.deps'))
    from pysat.solvers import Glucose4


def physical(n):
    return sorted((a,b) for a in range(1<<n) for b in range(a+1,1<<n) if (a^b).bit_count()==1)


def downset_orientations(d):
    """Truth tables saturated downwards after each of the independently chosen bit reversals."""
    lower_pairs = [(x,x^(1<<k)) for x in range(1<<d) for k in range(d) if not (x>>k)&1]
    return [[(1<<(lo^t),1<<(hi^t)) for lo,hi in lower_pairs] for t in range(1<<d)]


def mixed(table, orientations):
    return all(any(table&hi and not table&lo for lo,hi in sign) for sign in orientations)


def dimacs_clauses(raw):
    return [list(map(int,line.split()[:-1])) for line in raw.splitlines()[1:]]


def run(record):
    started=time.process_time()
    results={}
    for n in (2,3,4):
        edges=physical(n)
        orientations=downset_orientations(n-1)
        counts=[]
        for i in range(n):
            col=[k for k,(x,y) in enumerate(edges,1) if x^y==1<<i]
            _,rules=suffix(n,len(edges),[i])
            good=0
            with Glucose4(bootstrap_with=rules) as s:
                for table in range(1<<len(col)):
                    pins=[e if table&(1<<j) else -e for j,e in enumerate(col)]
                    expected=mixed(table,orientations)
                    assert s.solve(assumptions=pins)==expected
                    good+=expected
            counts.append(good)
        results[str(n)]=dict(tables_per_cross_axis=1<<(1<<(n-1)),nonunate=counts)
    n=3;edges=physical(n)
    cols=[[j for j,(x,y) in enumerate(edges) if x^y==1<<i] for i in range(n)]
    orientations=downset_orientations(n-1)
    _,rules=suffix(n,len(edges),range(n))
    good=0
    with Glucose4(bootstrap_with=rules) as s:
        for graph in range(1<<len(edges)):
            masks=[sum(((graph>>j)&1)<<p for p,j in enumerate(col)) for col in cols]
            ok=all(mixed(mask,orientations) for mask in masks)
            pins=[k+1 if graph&(1<<k) else -(k+1) for k in range(len(edges))]
            assert s.solve(assumptions=pins)==ok
            good+=ok
    results['joint_Q3']=[1<<len(edges),good]

    edges=physical(8);ids={e:k+1 for k,e in enumerate(edges)}
    _,extra=suffix(8,3056,range(8))
    raw,facts=make()
    controls={}
    with Glucose4(bootstrap_with=extra) as overlay, Glucose4(bootstrap_with=dimacs_clauses(raw)) as full:
        for name in ['paired-299-299.edges','A-with-squares.edges','signed-downsets']:
            if name=='signed-downsets':
                # 88/85 aligned by construction. Each column is an initial weighted binary segment.
                G=set()
                for i in range(8):
                    col=[e for e in edges if e[0]^e[1]==1<<i]
                    G.update(col[:88 if i==0 else 85])
            else:
                pairs=[tuple(map(int,line.split())) for line in (HERE.parent/'layers'/name).read_text().splitlines()]
                # Move the single 88 direction in the archived examples to direction zero.
                def rotate(x):
                    return x^65 if (x & 1)!=((x>>6) & 1) else x
                G={tuple(sorted((rotate(x),rotate(y)))) for x,y in pairs}
            pins=[i if e in G else -i for e,i in ids.items()]
            sizes=[sum((x^y)==1<<j for x,y in G) for j in range(8)]
            bad=sum(all(tuple(sorted(e)) in G for e in [(x,x|a),(x,x|b),(x|a,x|a|b),(x|b,x|a|b)])
                    for i,j in combinations(range(8),2) for a,b in [(1<<i,1<<j)] for x in range(256) if not x&(a|b))
            truth=[]
            for i in range(8):
                col=[(x,y) in G for x,y in edges if x^y==1<<i]
                truth.append(mixed(sum(int(bit)<<j for j,bit in enumerate(col)),downset_orientations(7)))
            accept=overlay.solve(assumptions=pins)
            compound=full.solve(assumptions=pins)
            assert accept==all(truth)
            assert compound==(sizes==facts["profile"] and bad==0 and all(truth))
            controls[name]=dict(sizes=sizes,squares=bad,overlay=accept,compound=compound)
    assert results["joint_Q3"]==[4096,8]
    assert controls["A-with-squares.edges"]["sizes"]==facts["profile"]
    assert controls["A-with-squares.edges"]["squares"]==22
    assert controls["paired-299-299.edges"]["squares"]==0
    assert not controls["signed-downsets"]["overlay"]
    out=dict(small=results,physical=controls)
    path=HERE/'check.json'
    if record:path.write_text(json.dumps(dict(checked=out,cpu=round(time.process_time()-started,3)),indent=2)+'\n')
    else:assert json.loads(path.read_bytes())["checked"]==out
    print(json.dumps(out))


if __name__=='__main__':
    run('--record' in sys.argv)

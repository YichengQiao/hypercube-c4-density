"""Independently inspect stored satisfying physical assignments and a truncated refutation."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import subprocess
import tempfile

from run import HERE, atom_files, physical


def edge(u,v):
    bit=u^v
    assert bit.bit_count()==1
    return 8*min(u,v)+bit.bit_length()-1


def endpoints(e):
    x,i=divmod(e,8)
    return x,x^(1<<i)


def faces():
    found=set()
    for x,y in combinations(range(256),2):
        delta=x^y
        if delta.bit_count()!=2:
            continue
        i=delta&-delta
        u,v=x^i,y^i
        found.add(tuple(sorted([edge(x,u),edge(x,v),edge(y,u),edge(y,v)])))
    assert len(found)==1792
    return list(found)


def physical_cost(selected,switches,squares):
    g=set(selected)
    T=set(switches)
    U=g|T
    touched=[set(f) for f in squares if T.intersection(f)]
    even=[f for f in touched if len(T&f)%2==1]
    assert len(even)==53
    vertices={v for e in T for v in endpoints(e)}
    stars={v:{edge(v,v^(1<<i)) for i in range(8)} for v in vertices}
    def q(deg):
        return (deg-5)*(deg-6)//2
    def opposites(word,f):
        pair=f&word
        return len(pair)==2 and len({e%8 for e in pair})==1
    assert all((len(g&f)+len(T&f))%2==1 for f in touched)
    assert all(len(g&f)<4 for f in even)
    r=len(T-g)
    cost_u=sum(q(len(U&s)) for s in stars.values())+sum(opposites(U,f) for f in touched)
    full_u=sum(U.issuperset(f) for f in touched)
    cost_g=sum(q(len(g&s)) for s in stars.values())+sum(opposites(g,f) for f in even)
    zero_g=sum(not g.intersection(f) for f in even)
    assert 3*r+1+cost_u<=full_u and 1+cost_g<=zero_g
    hist=Counter(len(g.intersection(s)) for s in squares)
    return dict(r=r,union_slack=full_u-cost_u-3*r-1,target_slack=zero_g-cost_g-1,
                selected_edges=len(g),all_square_hist=[hist[i] for i in range(5)])


def run():
    book=json.loads((HERE/'cases.json').read_bytes())
    squares=faces()
    costs={str(row['row']):physical_cost(row['local_positive_edges'],row['support'],squares)
           for row in book['cases'] if row['status']=='SAT'}
    assert len(costs)==19 and all(x['selected_edges']<683 for x in costs.values())
    with tempfile.TemporaryDirectory(prefix='cube57-drat-negative-') as work:
        tmp=Path(work)
        _,raw,_=atom_files(0)
        (tmp/'formula').write_bytes(raw)
        (tmp/'truncated').write_bytes(b'0\n')
        subprocess.run(['gcc','-O2','-std=gnu99',str(physical.PROJECT/'proof/q6_recheck/drat-trim.c'),'-o',str(tmp/'drat-trim')],check=True,capture_output=True)
        p=subprocess.run([str(tmp/'drat-trim'),str(tmp/'formula'),str(tmp/'truncated')],capture_output=True)
        out=p.stdout+p.stderr
        assert b's VERIFIED' not in out and b's NOT VERIFIED' in out
    return dict(satisfied=costs,empty_proof_control='row 0, direct empty clause, s NOT VERIFIED')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--save',action='store_true')
    a=p.parse_args()
    out=run();path=HERE/'controls.json'
    if a.save:path.write_text(json.dumps(out,indent=2)+'\n')
    assert out==json.loads(path.read_bytes())
    rr=[x['selected_edges'] for x in out['satisfied'].values()]
    print(len(rr),min(rr),max(rr),out['empty_proof_control'])

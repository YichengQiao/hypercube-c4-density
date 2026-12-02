"""Independent physical audit and low-dimensional exhaustive projection tests."""
import argparse
import collections
import gzip
import hashlib
import itertools
import json
import os
import sys
import time
from pathlib import Path
import model

HERE=model.HERE
try:
    from pysat.solvers import Minisat22
except ImportError:
    if os.name=='nt':sys.path.insert(0,str(HERE.parents[2]/'proof/.deps'))
    from pysat.solvers import Minisat22

def decode(raw):
    first,*lines=raw.splitlines();p,fmt,top,n=first.split()
    rows=[]
    for l in lines:
        a=tuple(map(int,l.split()));assert a[-1]==0 and 0 not in a[:-1];rows.append(a[:-1])
    assert p==b'p' and fmt==b'cnf' and len(rows)==int(n)
    assert max(abs(x) for r in rows for x in r)==int(top)
    return rows

def physical(n):
    edges=[(a,b) for a in range(1<<n) for b in range(a+1,1<<n) if (a^b).bit_count()==1]
    # The larger endpoint differs by exactly one binary position; the numeric order matches axis index.
    idx={q:i+1 for i,q in enumerate(edges)};faces=[]
    for i in range(1<<n):
        for j in range(i+1,1<<n):
            diff=i^j
            if i&diff or diff.bit_count()!=2:continue
            neighbors=[x for x in range(1<<n) if (x^i).bit_count()==(x^j).bit_count()==1]
            assert len(neighbors)==2
            faces.append(frozenset(idx[tuple(sorted((p,k)))] for p in (i,j) for k in neighbors))
    return edges,faces

def small():
    n=3;edges,faces=physical(n);sets=collections.defaultdict(set);fixed=0
    _,_,words,_=model.compact(n,(0,)*n)
    _,rows,_,_=model.compact(n,(0,)*n)
    without=rows[:-sum(map(len,words))]
    with Minisat22(bootstrap_with=without) as solver:
        for bits in range(1<<12):
            g={i+1 for i in range(12) if bits>>i&1}
            p=tuple(sum(j in g for j,(u,v) in enumerate(edges,1) if u^v==1<<d) for d in range(3))
            ok=all(not f<=g for f in faces);pins=[r[0] for r in model.pins(words,p)]
            edge_pins=[j if j in g else -j for j in range(1,13)]
            assert solver.solve(assumptions=edge_pins+pins)==ok;fixed+=1
            # Each physical assignment has unique adder bits; flipping a single expected output is impossible.
            if ok:
                k=bits%len(pins);pins[k]*=-1
                assert not solver.solve(assumptions=edge_pins+pins);fixed+=1
                sets[p].add(bits)
        for profile in itertools.product(range(5),repeat=3):
            assert solver.solve(assumptions=[r[0] for r in model.pins(words,profile)])==bool(sets[profile])
    return dict(complete_E_inputs=4096,with_and_without_flips=fixed,all_profiles=125,feasible_profiles=sum(map(bool,sets.values())))

def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');arg=p.parse_args()
    t=time.process_time();es,faces=physical(8);raw=gzip.decompress((HERE/'type-a.cnf.gz').read_bytes());rows=decode(raw)
    assert len(es)==1024 and len(faces)==1792
    allfaces={frozenset(-k for k in r) for r in rows if len(r)==4 and all(-1024<=k<0 for k in r)}
    assert allfaces==set(faces)
    info=json.loads((HERE/'models.json').read_bytes());words=info['column_bits'];units=sum(map(len,words));prefix=rows[:-units]
    assert rows[-units:]==model.pins(words,(88,85,85,85,85,85,85,85))
    path=HERE.parents[2]/'verification/q8_odd_square_682.json';blob=path.read_bytes();saved=json.loads(blob)
    digest=hashlib.sha256(blob).hexdigest();assert digest=='edb710f7fb007d703cf6154966ffd2b615907097433945ebfa8701fa1239e70d'
    sel={tuple(e) for e in saved['edges']};index={e:i+1 for i,e in enumerate(es)};seed={index[e] for e in sel}
    prof=tuple(sum((u^v)==1<<d for u,v in sel) for d in range(8))
    assert len(seed)==682 and all(not f<=seed for f in faces)
    negatives=seed|{index[0,8]};nf=sum(f<=negatives for f in faces);assert nf==5
    def literals(s):return [k if k in s else -k for k in range(1,1025)]
    # Complete adder extension with actual 682 seed profile is a positive SAT control.
    with Minisat22(bootstrap_with=prefix) as sol:
        assert sol.solve(assumptions=literals(seed)+[r[0] for r in model.pins(words,prof)])
        new=list(prof);new[3]+=1
        assert not sol.solve(assumptions=literals(negatives)+[r[0] for r in model.pins(words,new)])
    # Exact requested profile but deliberately includes a full coordinate square.
    desired=set()
    for d,quota in enumerate(model.PROFILE):
        desired.update([idx for idx,(a,b) in enumerate(es,1) if a^b==1<<d][:quota])
    bad_full=sum(f<=desired for f in faces);assert bad_full>0
    with Minisat22(bootstrap_with=rows) as sol:
        assert not sol.solve(assumptions=literals(seed))
        assert not sol.solve(assumptions=literals(desired))
    data=dict(exact_physical_faces=len(allfaces),exact_physical_edges=len(es),type_A=list(model.PROFILE),
              physical_hash=digest,seed_edges=len(seed),seed_profile=list(prof),seed_full_squares=0,
              extra_edge=[0,8],planted_square_count=nf,exact_A_counter_control_full_squares=bad_full,
              Q3=small())
    f=HERE/'controls.json'
    if arg.record:f.write_text(json.dumps(dict(checked=data,cpu_s=time.process_time()-t),indent=2)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==data
    print(json.dumps(data))
if __name__=='__main__':main()

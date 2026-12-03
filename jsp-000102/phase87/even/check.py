"""Independent labelled far-facet audit. Run after far.py in Linux.

    python3 -B check.py /tmp/even87

Only the 122-row physical atlas and the two q's are mathematical inputs.
Exhaustion of that atlas and reduction to these q's are external. Compare
against reverse2.json, reverse7.json, far.json and e2,e7. No distance
conclusion is made. No result of the original pairing recursion is used
to prune. The scalar C++ code verifies the endpoints of every matching
used as a bound and realizes each reported maximum by independent sites.

For each ordered split u+v=85-q, normalization uses only simultaneous
signed coordinate permutations and sheet interchange. Interchange cannot
stabilize an arm: the unique q=38 coordinate is fixed and has odd sum.
The C++ code takes the least first sheet in each orbit of the remaining
group, recomputes its stabilizer and scans all labelled second sheets.
The second sheet is minimized under that stabilizer. No join is quotiented.

An independent set either omits the pivot or contains it and omits all
neighbors. On the remaining sites each verified disjoint edge forbids one
site. At an edgeless leaf omit every possible subset of the excess size.
This tests also independent sets that can grow and maximal ones of size
below the independence number. The final check uses the 480 within-sheet
and 192 transverse physical squares of Q7. All valid facets have 301 edges.
"""
import argparse
from collections import Counter
import gzip
import hashlib
from itertools import permutations
import json
from pathlib import Path
import resource
import subprocess
import tempfile
import time

P = Path(__file__).resolve().parent
def seal(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def run(exe, directory, k, q, bank, ref):
    assert sum(q)==246 and q.count(38)==1 and min(q)==38 and not any(x%2 for x in q)
    spec = set()
    for row in bank:
        assert len(row)==6 and sum(x.bit_count() for x in row)==132
        spec.update(permutations([x.bit_count() for x in row]))
    ordered={(s,t) for s in spec
             if (t:=tuple(85-a-b for a,b in zip(s,q))) in spec}
    sym=[p for p in permutations(range(6)) if all(q[i]==q[j] for i,j in enumerate(p))]
    assert len(sym)*128==ref['group']
    assert all(a!=b for a,b in ordered)
    expected = read(P/f'reverse{k}.json')['checked']
    arms = expected['arms']
    total = 0
    for i,arm in enumerate(arms):
        assert i==arm[0]
        s,t=arm[1:7],arm[7:13]
        orbit={(tuple(a[j] for j in p),tuple(b[j] for j in p))
               for a,b in [(s,t),(t,s)] for p in sym}
        assert orbit<=ordered
        ordered-=orbit
        total+=len(orbit)*arm[-2]*arm[-1]
    assert not ordered and total==ref['mass']
    physical=directory/f'e{k}'
    assert seal(physical)==ref['sha']
    text=''.join(' '.join(map(str,row))+'\n' for row in [[len(bank)],*bank,*arms])
    ans=subprocess.run([exe,physical],input=text,text=True,stdout=subprocess.PIPE,check=True)
    stat=[list(map(int,s.split())) for s in ans.stdout.splitlines()]
    assert [s[:32] for s in stat]==expected['stat']
    assert all(len(s)==34+28*3 for s in stat)
    columns=list(map(sum,zip(*stat)))
    assert columns[33]==ref['orbits']
    pairs,joins,grow=[{str(i+37):v for i,v in enumerate(columns[s::3]) if v}
                      for s in (34,35,36)]
    assert pairs==ref['pairs'] and joins==ref['facets']
    assert ref['stabs']=={'1':sum(pairs.values())}
    return dict(quota=q,arms=len(arms),all_labelled_pairs=total,pair_orbits=columns[33],
                tested_after_first_sheet_normalization=sum(columns[3:32]),
                eligible_before_second_sheet_normalization=sum(columns[4:32]),
                pairs=pairs,facets=joins,can_add_one_join=grow,vertex_nodes=columns[32],
                e_sha256=ref['sha'],stat_sha256=hashlib.sha256(ans.stdout.encode()).hexdigest())

def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+c.ru_utime+c.ru_stime

def main():
    if not __debug__:
        raise ValueError("assertions required")
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('directory',type=Path)
    a.add_argument('--record',action='store_true')
    opt=a.parse_args()
    start=cpu()
    clock=time.monotonic()
    atlas=P.parents[1]/'phase64/census/atlas132.json.gz'
    bank=[r[:6] for r in json.loads(gzip.decompress(atlas.read_bytes()))['graphs']]
    assert len(bank)==122
    specs=read(P.parents[1]/'phase81/q4/ledger.json')['pending']
    checked={}
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'verify'
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-UNDEBUG',P/'check.cpp','-o',exe],check=True)
        for k in [2,7]:
            checked[str(k)]=run(exe,opt.directory,k,specs[k],bank,read(P/'far.json')['checked'][str(k)])
            print(k,checked[str(k)],flush=True)
    answer=dict(checked=checked,cpu_s=cpu()-start,wall_s=time.monotonic()-clock,
                child_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    out=P/'audit.json'
    if opt.record:
        out.write_text(json.dumps(answer,indent=2)+'\n')
    else:
        assert read(out)['checked']==checked
    print("CPU",answer['cpu_s'])

if __name__=='__main__':
    main()

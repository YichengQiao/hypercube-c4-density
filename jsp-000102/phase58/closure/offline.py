"""Cold replay after extracting the phase-58 raw/corner release. Python 3 and GCC only."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import hashlib
import json
import resource
import subprocess
import sys
import tempfile
import time

D=Path(__file__).resolve().parent
sys.path.insert(0,str(D/'source'))
import physical
from canonical_key import key

def sha(x):return hashlib.sha256(x).hexdigest()

def faces():
    def code(x,y):return 8*min(x,y)+(x^y).bit_length()-1
    ret=set()
    for x,y in combinations(range(256),2):
        v=x^y
        if v.bit_count()!=2:continue
        a=v&-v;b=a^v
        ret.add(frozenset((code(x,x^a),code(x,x^b),code(y,y^a),code(y,y^b))))
    assert len(ret)==1792
    return ret

def ep(e):
    x,i=divmod(e,8);return x,x^(1<<i)

def budget(switches,selected,fs):
    t=set(switches);g=set(selected);u=g|t
    hit=[f for f in fs if f&t];even=[f for f in hit if len(t&f)%2]
    pts={x for e in t for x in ep(e)}|{x for f in even for e in f for x in ep(e)}
    assert all((len(f&g)+len(f&t))%2==1 for f in hit)
    assert all(len(f&g)<4 for f in even)
    def q(word):
        val=0
        for x in pts:
            d=sum(8*(x&~(1<<i))+i in word for i in range(8))
            val+=(d-5)*(d-6)//2
        return val
    def opp(word,fs):
        return sum(len(f&word)==2 and len({e%8 for e in f&word})==1 for f in fs)
    fq=sum(f<=u for f in hit);z=sum(not(f&g) for f in even)
    right_u=fq-q(u)-opp(u,hit)-3*len(t-g)
    right_g=z-q(g)-opp(g,even)
    return (2048+min(right_u,right_g))//3,len(pts)

def gate_model(c,g):
    m=c.extend_raw(g)
    return all(any(m[abs(l)]==(l>0) for l in cl) for cl in c.cl)

def physical_clauses(c,T,fs,geom):
    """Recover the direct four-edge clauses without using the generator's face order."""
    T=set(T)
    touched=[f for f in fs if T&f]
    d=[f for f in touched if len(T&f)%2]
    roots={x for e in T for x in ep(e)}|{x for f in d for e in f for x in ep(e)}
    used=set.union(set(),*touched)|{8*(x&~(1<<i))+i for x in roots for i in range(8)}
    full=sum(len(T&f)>=2 for f in touched)
    assert (len(d),full,full-1,len(roots),len(used))==(
        geom['eligible_empty'],geom['eligible_full'],geom['budget'],geom['charge_vertices'],geom['physical_edges'])
    expected=set()
    for f in touched:
        edges=sorted(f);even=len(f&T)%2
        for pattern in range(16):
            if pattern.bit_count()%2==even or (even and pattern==15):
                expected.add(tuple(sorted(-(e+1) if pattern>>j&1 else e+1 for j,e in enumerate(edges))))
    direct={tuple(sorted(cl)) for cl in c.cl if len(cl)==4 and all(abs(l)<=2048 for l in cl)}
    assert direct==expected

def main():
    st=time.monotonic();m=json.loads((D/'corner-manifest.json').read_bytes());cases=m['cases']
    assert sha((D/'source/physical.py').read_bytes())==m['physical_code_sha256']
    assert sha((D/'source/drat-trim.c').read_bytes())==m['checker_sha256']
    parent=(D/'parent-manifest.json').read_bytes()
    assert sha(parent)==m['parent_manifest_sha256']
    parent_rows=json.loads(parent)['cases']
    ids=[r['row'] for r in parent_rows if r['status']=='SAT']
    prev={r['row'] for r in parent_rows if r['status']=='UNSAT'}
    assert len(ids)==len(set(ids))==349 and len(prev)==183 and not prev&set(ids)
    assert [r['row'] for r in cases]+m['unprocessed']==ids==m['scope']
    data=gzip.decompress((D/'source/remaining.txt.gz').read_bytes())
    assert sha(data)==m['raw_ledger_sha256']
    catalogue=[list(map(int,row.split())) for row in data.splitlines()]
    physical.readrow=lambda i:catalogue[i]
    old=(D/'pilot-cases.json').read_bytes()
    assert sha(old)==m['pilot_sha256'];pbook=json.loads(old)['cases']
    for a,b in zip([r for r in pbook if r['mode']=='raw_corners'],cases[:8],strict=True):
        assert all(a[k]==b[k] for k in ('row','cnf_sha256','variables','clauses','conflicts','proof_sha256','proof_bytes'))
    sts=Counter(r['status'] for r in cases);types=set();fs=faces()
    proofs={D/'proofs'/f"{r['row']}.drat.gz" for r in cases if r['status']=='UNSAT'}
    assert proofs==set((D/'proofs').glob('*.drat.gz'))
    assert set(ids)<=set(range(len(catalogue)))
    # Include the prior 183 in the actual canonical comparison.
    for i in sorted(set(ids)|prev):
        k,_=key([ep(e) for e in catalogue[i]])
        assert len(k)==53 and k not in types;types.add(k)
    with tempfile.TemporaryDirectory(prefix='cube58-offline-') as folder:
        t=Path(folder);exe=t/'checker'
        subprocess.run(['gcc','-O2','-std=gnu99',str(D/'source/drat-trim.c'),'-o',str(exe)],check=True,capture_output=True)
        for j,r in enumerate(cases):
            i=r['row'];assert r['support']==catalogue[i]
            c,geom=physical.make(i,None,spins=False,roots_mode='empties')
            raw=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in c.cl)).encode()
            assert sha(raw)==r['cnf_sha256'] and geom==r['geometry'] and c.n==r['variables'] and len(c.cl)==r['clauses']
            physical_clauses(c,catalogue[i],fs,geom)
            if r['status']=='UNSAT':
                proof=gzip.decompress((D/'proofs'/f'{i}.drat.gz').read_bytes())
                assert len(proof)==r['proof_bytes'] and sha(proof)==r['proof_sha256']
                a=t/'in.cnf';b=t/'proof.drat';a.write_bytes(raw);b.write_bytes(proof)
                log=subprocess.check_output([str(exe),str(a),str(b)],stderr=subprocess.STDOUT)
                assert b's VERIFIED' in log
            elif r['status']=='SAT':
                g=r['local_positive_edges']
                assert len(g)==len(set(g)) and set(g)<=set(physical.edges) and gate_model(c,g)
                bound,n=budget(catalogue[i],g,fs)
                assert n==geom['charge_vertices'] and bound>=683
            else:assert r['status']=='UNKNOWN'
            if (j+1)%100==0:print('verified',j+1,flush=True)
        del c
        # Genuine physical control: an actual square-free spin reconstruction with 543 edges.
        witness=next(r['checked'] for r in pbook if r['mode']=='spin_endpoints' and r['row']==8)
        g=set(witness['edges']);T=set(catalogue[8])
        assert len(g)==witness['count']==543 and list(witness['hist'])==[sum(len(g&f)==i for f in fs) for i in range(5)]
        assert all(len(g&f)<4 and (len(g&f)+len(T&f))%2==1 for f in fs)
        threshold,n=budget(T,g,fs)
        assert len(g)<=threshold<683
        for value in (threshold,threshold+1):
            c,geom=physical.make(8,None,spins=False,roots_mode='empties',target=value)
            assert geom['charge_vertices']==n
            assert gate_model(c,g)==(value==threshold)
            del c
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    return dict(status_counts=dict(sts),prior_disjoint_orbits=len(types),unprocessed=m['unprocessed'],
        local_sat_indices=[r['row'] for r in cases if r['status']=='SAT'],
        capped_indices=[r['row'] for r in cases if r['status']=='UNKNOWN'],
        physical_control={'row':8,'edges':len(g),'accepts_at':threshold,'rejects_at':threshold+1,'vertices':n},
        verified_drat_bytes=sum(r.get('proof_bytes',0) for r in cases),
        wall_seconds=round(time.monotonic()-st,4),cpu_seconds=round(time.process_time()+child.ru_stime+child.ru_utime,4),
        max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,child.ru_maxrss))

if __name__=='__main__':print(json.dumps(main()))

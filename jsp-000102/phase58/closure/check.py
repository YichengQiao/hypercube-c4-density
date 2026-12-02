"""Two bounded all-role refinements on eight locally satisfiable phase-57 signatures."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import resource
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]/'phase57'
sys.path.insert(0,str(BASE/'spins'))
import physical

BUDGET=20000
GOAL=['raw_closed','spin_corners']
def sha(raw):return hashlib.sha256(raw).hexdigest()


def inputs():
    raw=(BASE/'extension/full-manifest.json').read_bytes()
    assert sha(raw)=='359da5f007288494b9065b81d0556c9ec5723bd03bdea93191a02c5e0eec7c07'
    return [c for c in json.loads(raw)['cases'] if c['status']=='SAT'][:8]


def produce(entry,mode):
    idx=entry['row']
    rawmode=mode=='raw_closed'
    c,geom=physical.make(idx,None,spins=not rawmode,roots_mode='endpoints' if rawmode else 'empties')
    def dimacs():
        return (f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in c.cl)).encode()
    T=set(entry['support'])
    if rawmode:
        assert sha(dimacs())==entry['cnf_sha256']
        existing={abs(l)-1 for cl in c.cl for l in cl if abs(l)<c.one}
        assert existing<=set(physical.edges)
        added=[f for f in physical.faces if set(f)<=existing and not T.intersection(f)]
        for f in added:
            for pat in range(16):
                if pat.bit_count()%2==0:
                    c.cl.append([-(edge+1) if pat>>j&1 else edge+1 for j,edge in enumerate(f)])
        old=set(entry['local_positive_edges'])
        geom.update(new_odd_squares=len(added),pilot_solution_violations=sum(len(old.intersection(f))%2==0 for f in added))
    return c,geom,dimacs()


def physical_graph(row,word,spins):
    T=set(word)
    E=sorted(8*x+i for x in range(256) for i in range(8) if not x&(1<<i))
    chosen=set()
    for e in E:
        x,i=divmod(e,8)
        a=spins>>x&1
        b=spins>>(x^(1<<i))&1
        on=(a==b)^((x&((1<<i)-1)).bit_count()%2==1)^(e in T)
        if on:chosen.add(e)
    F=set()
    for x,y in combinations(range(256),2):
        z=x^y
        if z.bit_count()!=2:continue
        a=z&-z;b=z^a
        F.add(tuple(sorted(8*min(v,v^t)+(t.bit_length()-1) for v,t in ((x,a),(x,b),(y,a),(y,b)))))
    assert len(F)==1792
    hist=Counter(len(chosen.intersection(f)) for f in F)
    assert hist[4]==0 and sum(hist[n] for n in (0,2,4))==53
    assert all((len(chosen.intersection(f))+len(T.intersection(f)))%2==1 for f in F)
    return dict(count=len(chosen),hist=[hist[k] for k in range(5)],edges=sorted(chosen))


def check_model(c,m):assert all(any((m[abs(l)] if l>0 else not m[abs(l)]) for l in f) for f in c.cl)


def solve(entry,mode,c,raw,t):
    from pysat.solvers import Glucose4
    st=time.process_time()
    with Glucose4(bootstrap_with=c.cl,with_proof=True) as s:
        s.conf_budget(BUDGET);answer=s.solve_limited()
        e=dict(status={False:'UNSAT',True:'SAT',None:'UNKNOWN'}[answer],conflicts=s.accum_stats()['conflicts'])
        if answer is False:
            proof=('\n'.join(s.get_proof())+'\n').encode()
            assert proof.splitlines()[-1]==b'0'
            e.update(proof_sha256=sha(proof),proof_bytes=len(proof))
            f=HERE/'proofs'/f'{entry["row"]}-{mode}.drat.gz'
            f.parent.mkdir(exist_ok=True)
            f.write_bytes(gzip.compress(proof,compresslevel=6,mtime=0))
        elif answer is True:
            val=[False]+[v>0 for v in s.get_model()]
            check_model(c,val)
            # Save the exact auxiliary bits so either formulation can be replayed.
            packed=sum(int(v)<<i for i,v in enumerate(val))
            data=packed.to_bytes((len(val)+7)//8,'little')
            e.update(model_bytes=len(data),model_sha256=sha(data))
            f=HERE/'models'/f'{entry["row"]}-{mode}.bin.gz'
            f.parent.mkdir(exist_ok=True)
            f.write_bytes(gzip.compress(data,mtime=0))
    e['solver_cpu_seconds']=round(time.process_time()-st,5)
    return e


def verify(idx,entry,mode,case,c,raw,t,checker):
    status=case['status']
    if status=='UNSAT':
        proof=gzip.decompress((HERE/'proofs'/f'{idx}-{mode}.drat.gz').read_bytes())
        assert len(proof)==case['proof_bytes'] and sha(proof)==case['proof_sha256']
        f=t/'input';g=t/'proof'
        f.write_bytes(raw);g.write_bytes(proof)
        log=subprocess.check_output([str(checker),str(f),str(g)],stderr=subprocess.STDOUT)
        assert b's VERIFIED' in log
        return 'drat-trim VERIFIED'
    if status=='SAT':
        data=gzip.decompress((HERE/'models'/f'{idx}-{mode}.bin.gz').read_bytes())
        assert len(data)==case['model_bytes'] and sha(data)==case['model_sha256']
        model=[bool(data[i//8]>>(i%8)&1) for i in range(c.n+1)]
        check_model(c,model)
        if mode.startswith('spin_'):
            spins=sum(int(model[x+1])<<x for x in range(256))
            return physical_graph(idx,entry['support'],spins)
        return 'verified local satisfying assignment'
    assert status=='UNKNOWN'
    return 'budget only'


def usage():
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+child.ru_stime+child.ru_utime


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--discover',action='store_true');ap.add_argument('--receipt',type=Path)
    a=ap.parse_args();seeds=inputs();ids=[e['row'] for e in seeds];file=HERE/'cases.json'
    known={} if a.discover else {(k['row'],k['mode']):k for k in json.loads(file.read_bytes())['cases']}
    assert ids==[8,13,22,24,26,28,29,30]
    rows=[];wall=time.monotonic();before=usage()
    with tempfile.TemporaryDirectory(prefix='phase58-cl-') as folder:
        t=Path(folder);checker=t/'checker';src=physical.PROJECT/'proof/q6_recheck/drat-trim.c'
        subprocess.run(['gcc','-O2','-std=gnu99',str(src),'-o',str(checker)],check=True,capture_output=True)
        for mode in GOAL:
            for e in seeds:
                idx=e['row'];c,geom,raw=produce(e,mode)
                common=dict(mode=mode,row=idx,cnf_sha256=sha(raw),variables=c.n,clauses=len(c.cl),geometry=geom)
                if a.discover:case=common|solve(e,mode,c,raw,t)
                else:
                    case=known[(idx,mode)];assert all(case[k]==v for k,v in common.items())
                checked=verify(idx,e,mode,case,c,raw,t,checker)
                if a.discover:case['checked']=checked
                else:assert case['checked']==checked
                rows.append(case)
                print(mode,idx,case['status'],case['conflicts'],geom['charge_vertices'],str(checked)[:75],flush=True)
    if a.discover:
        file.write_text(json.dumps({'budget':BUDGET,'cases':rows},separators=(',',':'))+'\n')
    result=dict(input_manifest_sha256=sha((BASE/'extension/full-manifest.json').read_bytes()),casefile_sha256=sha(file.read_bytes()),
                status=dict(Counter(k['status'] for k in rows)),cpu_seconds=round(usage()-before,4),
                wall_seconds=round(time.monotonic()-wall,4),
                max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
    if a.receipt:a.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(result)

if __name__=='__main__':main()

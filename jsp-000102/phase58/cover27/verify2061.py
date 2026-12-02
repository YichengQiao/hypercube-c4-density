"""Run after extracting last2061.zip. All original and added formula data are rebuilt offline."""
from itertools import combinations
from pathlib import Path
import gzip,hashlib,json,resource,subprocess,sys,tempfile,time

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'source'))
import physical

def sha(s):return hashlib.sha256(s).hexdigest()

def main():
    st=time.monotonic();base=json.loads((ROOT/'base-row.json').read_bytes())
    last=json.loads((ROOT/'last2061.json').read_bytes())['steps']
    assert len(last)==1 and base['row']==2061 and base['status']=='SAT'
    p=last[0];assert p['status']=='UNSAT' and p['row']==2061 and p['roots_radius']==0
    assert sha((ROOT/'source/physical.py').read_bytes())==base['physical_code_sha256']
    ledger=gzip.decompress((ROOT/'source/remaining.txt.gz').read_bytes())
    assert sha(ledger)=='64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea'
    T=list(map(int,ledger.splitlines()[2061].split()))
    assert T==base['support']
    physical.readrow=lambda i:T if i==2061 else None
    c,geom=physical.make(2061,None,spins=False,roots_mode='empties')
    def raw():
        return (f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,x))+' 0\n' for x in c.cl)).encode()
    assert geom==base['geometry']==p['original'] and sha(raw())==base['cnf_sha256']
    selected=base['local_positive_edges'];val=c.extend_raw(selected)
    assert all(any(val[abs(x)]==(x>0) for x in cl) for cl in c.cl)
    used={abs(l)-1 for cl in c.cl for l in cl if 0<abs(l)<c.one}
    switch=set(T)
    # Independent recovery using physical diagonals and least endpoints.
    def e(x,y):return 8*min(x,y)+(x^y).bit_length()-1
    direct=set()
    for x,y in combinations(range(256),2):
        diff=x^y
        if diff.bit_count()!=2:continue
        a=diff&-diff;b=diff^a
        f=frozenset((e(x,x^a),e(x,x^b),e(y,y^a),e(y,y^b)))
        if f<=used and not f&switch:direct.add(f)
    assert len(direct)==p['supplementary_odd_squares']==277
    added=[f for f in physical.faces if set(f)<=used and not set(f)&switch]
    assert {frozenset(f) for f in added}==direct and len(added)==len(direct)
    for f in added:
        for mask in range(16):
            if mask.bit_count()%2==0:c.cl.append([-(e+1) if mask>>k&1 else e+1 for k,e in enumerate(f)])
    assert sum(not any(val[abs(x)]==(x>0) for x in cl) for cl in c.cl)==p['old_extension_falsified_clauses']==123
    cnf=raw()
    assert sha(cnf)==p['cnf_sha256'] and (c.n,len(c.cl))==(p['variables'],p['clauses'])
    pr=gzip.decompress((ROOT/'2061.drat.gz').read_bytes())
    assert sha(pr)==p['proof_sha256'] and len(pr)==p['proof_bytes']
    src=ROOT/'source/drat-trim.c';assert sha(src.read_bytes())==base['checker_sha256']
    with tempfile.TemporaryDirectory(prefix='last2061-') as tmp:
        t=Path(tmp);exe=t/'checker';f=t/'input';proof=t/'proof'
        subprocess.run(['gcc','-O2','-std=gnu99',str(src),'-o',str(exe)],check=True,capture_output=True)
        f.write_bytes(cnf);proof.write_bytes(pr)
        out=subprocess.check_output([str(exe),str(f),str(proof)],stderr=subprocess.STDOUT)
        assert b's VERIFIED' in out
    chi=resource.getrusage(resource.RUSAGE_CHILDREN)
    return dict(result='s VERIFIED',row=2061,unchanged_vertices=geom['charge_vertices'],physical_bits=len(used),
                new_odd_faces=len(direct),new_clauses=8*len(direct),rejected_old_model_on_faces=123,
                cpu_seconds=round(time.process_time()+chi.ru_utime+chi.ru_stime,4),wall_seconds=round(time.monotonic()-st,4),
                peak_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,chi.ru_maxrss))
if __name__=='__main__':print(json.dumps(main()))

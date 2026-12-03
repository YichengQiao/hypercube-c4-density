"""Compile every disjoint terminal range and verify the ledger union."""
import argparse,json,subprocess,sys,time,concurrent.futures,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
bounds=[0,1497,2995,3290,3570,3594]
jobs=list(zip(bounds,bounds[1:]))
def main():
    start=time.monotonic()
    p=argparse.ArgumentParser()
    p.add_argument('--lean',type=Path)
    p.add_argument('--jobs',type=int,choices=(1,2,3),default=1)
    p.add_argument('--record',action='store_true')
    t=p.parse_args()
    def run(b):
        key='P246_%d_%d'%b
        if t.lean:
            subprocess.run([sys.executable,'-B',str(D/'build.py'),'--lean',str(t.lean.resolve()),
              '--batch',*map(str,b),*(['--record']if t.record else [])],check=True)
        src=D/(key+'.json');r=json.loads(src.read_bytes())
        assert r['checked']['ids']==list(range(*b))
        assert "'"+key+".covered' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]"==r['usage'][key]['output']
        return key,hashlib.sha256(src.read_bytes()).hexdigest(),r
    with concurrent.futures.ThreadPoolExecutor(t.jobs)as pool:
        rows=list(pool.map(run,[jobs[i]for i in (0,1,4,2,3)]))
    assert sorted(i for _,_,q in rows for i in q['checked']['ids'])==list(range(3594))
    f=D/'all.json';checks={a:b for a,b,_ in rows}
    elapsed=time.monotonic()-start
    out=dict(checked=checks,recorded_cpu=sum(q['cpu_s']for _,_,q in rows),jobs=t.jobs,
        actual_wall_s=elapsed if t.lean else None,
        max_lean_kib=max(q['peak_lean_kib'] for _,_,q in rows),
        lrat_bytes=sum(q['traces']for _,_,q in rows))
    if t.record:f.write_text(json.dumps(out,indent=2)+'\n')
    else:assert json.loads(f.read_text())['checked']==checks
    if not t.lean:print("Receipt check only.")
    print(out,flush=True)
if __name__=='__main__':main()

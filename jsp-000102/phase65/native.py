"""Rebuild the primary physical checks, fixed-axis prices and archived ledger in a clean tree."""
import argparse, hashlib, json, os, shutil, subprocess, sys, tempfile, time, urllib.request, zipfile
from pathlib import Path
D=Path(__file__).resolve().parent
P=D.parents[1]
def main():
    import resource
    p=argparse.ArgumentParser();p.add_argument('--oracle-dir',type=Path);p.add_argument('--receipt',type=Path);a=p.parse_args()
    lock=json.loads((D/'native-sources.json').read_bytes());env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1')
    logs=[]
    with tempfile.TemporaryDirectory(prefix='eight-native65-') as td:
        top=Path(td);work=top/'jsp-000102/phase65';oracle=top/'oracle'
        for name,h in lock.items():
            raw=(P/name).read_bytes();assert hashlib.sha256(raw).hexdigest()==h,name
            dst=top/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(raw)
        prior=top/'jsp-000102/phase61/upper'
        sys.path.insert(0,str(prior))
        from portable import SOURCES,URL
        oracle.mkdir()
        for name,(url,h) in SOURCES.items():
            raw=(a.oracle_dir/name).read_bytes() if a.oracle_dir else urllib.request.urlopen(URL+url,timeout=60).read()
            assert hashlib.sha256(raw).hexdigest()==h,name
            (oracle/name).write_bytes(raw)
        with zipfile.ZipFile(work/'ledger53.zip') as z:z.extractall(top/'jsp-000102')
        def run(name,script,*args):
            start=time.monotonic();r0=resource.getrusage(resource.RUSAGE_CHILDREN)
            q=subprocess.run([sys.executable,'-B',str(script),*map(str,args)],cwd=script.parent,env=env,text=True,capture_output=True)
            r1=resource.getrusage(resource.RUSAGE_CHILDREN)
            if q.returncode:raise RuntimeError(q.stderr+'\n'+q.stdout)
            out=q.stdout.strip()
            if name=='positive':v=json.loads(out);assert v['coordinate_faces_checked']==1792 and v['distinct_unit_edges']==682 and v['accepted']
            if name=='controls':v=json.loads(out);assert not v['old_witness_plus_0_8']['accepted']
            logs.append(dict(name=name,stdout=out,cpu_s=round(r1.ru_utime+r1.ru_stime-r0.ru_utime-r0.ru_stime,4),
                    wall_s=round(time.monotonic()-start,4),child_maxrss_kib=r1.ru_maxrss))
            print(name,logs[-1]['cpu_s'],flush=True)
        run('positive',top/'verification/verify.py',top/'verification/q8_odd_square_682.json','--edges','682')
        run('controls',top/'verification/check_tests.py')
        run('phase53',top/'jsp-000102/phase53/finite/replay.py','--ledger')
        for f in ['charges','replay','halfcheck']:run(f,work/'facets'/(f+'.py'))
        run('direction_price',work/'facets/oriented.py','--oracle-dir',oracle)
    if a.receipt:a.receipt.write_text(json.dumps(dict(cpu_s=round(sum(row['cpu_s'] for row in logs),4),steps=logs),indent=1)+'\n')
if __name__=='__main__':main()

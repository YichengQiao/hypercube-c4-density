"""Rebuild the local physical lemmas in an empty directory; --objects reuses six imports."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, tempfile, time
HERE=Path(__file__).resolve().parent;BASE=HERE.parents[1]
MODULES=[(62,'Full62'),(62,'Lift62'),(63,'Parity63'),(63,'Triple63'),(64,'Matching64'),(65,'Axis65'),(66,'Signed66'),(66,'Tariff66')]
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--objects',type=Path);p.add_argument('--record',action='store_true')
    a=p.parse_args();exe=a.lean.resolve()
    v=subprocess.check_output([exe,'--version'],text=True).strip();assert '4.19.0' in v
    result=[]; started=time.perf_counter()
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp)
        for stage,name in MODULES:
            f=BASE/f'phase{stage}'/'global'/(name+'.lean');sha=hashlib.sha256(f.read_bytes()).hexdigest()
            if a.objects and stage!=66:shutil.copyfile(a.objects/(name+'.olean'),d/(name+'.olean'));continue
            shutil.copyfile(f,d/f.name)
            t=time.perf_counter()
            env={**os.environ,'LEAN_PATH':str(d)}
            o=subprocess.run([exe,'-j','1','-DwarningAsError=true','-o',name+'.olean',str(d/f.name)],cwd=d,env=env,check=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            result.append((name,sha,round(time.perf_counter()-t,3),o.stdout.splitlines()))
        axioms=result[-2][-1]+result[-1][-1]
        assert len(axioms)==4 and all('depends on axioms:' in x and set(x.split('[')[1].split(']')[0].split(', '))<= {'propext','Classical.choice','Quot.sound'} for x in axioms)
    rec=dict(version=v,mode='six imported objects reused' if a.objects else 'empty cache',modules=result,
             elapsed_seconds=round(time.perf_counter()-started,3))
    if a.record:(HERE/'lean.json').write_text(json.dumps(rec,indent=1)+'\n')
    print(rec,flush=True)
if __name__=='__main__':main()


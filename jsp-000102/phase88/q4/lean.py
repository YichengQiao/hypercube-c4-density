"""Cold rebuild the three-module proof using Lean 4.19.0."""
import argparse,hashlib,json,os,shutil,subprocess,tempfile,time
from pathlib import Path
def main():
 p=argparse.ArgumentParser()
 p.add_argument('--lean',default='lean')
 p.add_argument('--record',action='store_true')
 a=p.parse_args()
 exe=shutil.which(a.lean)
 assert exe
 exe=str(Path(exe).resolve())
 here=Path(__file__).resolve().parent
 version=subprocess.check_output([exe,'--version'],text=True).strip()
 assert 'version 4.19.0' in version
 sh={};axioms=[];t=time.monotonic()
 with tempfile.TemporaryDirectory()as d:
    env=dict(os.environ,LEAN_PATH=d)
    for f in (here.parents[1]/'phase85/q5/Rect85.lean',here.parents[1]/'phase87/q1/Price87.lean',here/'Path88.lean'):
       s=f.read_text(encoding='utf8').encode()
       sh[f.name]=hashlib.sha256(s).hexdigest()
       (Path(d)/f.name).write_bytes(s)
       out=subprocess.check_output([exe,'-j1','-o',f.stem+'.olean',f.name],env=env,cwd=d,encoding='utf8')
       assert 'sorry'not in out and 'ofReduceBool'not in out
       axioms.extend(v for v in out.splitlines()if v.startswith("'Path88."))
 assert len(axioms)==3
 z=dict(checked=dict(sha256=sh,axioms=axioms),version=version,wall=time.monotonic()-t)
 f=here/'lean.json'
 if a.record:f.write_text(json.dumps(z,indent=2)+'\n')
 else:assert z['checked']==json.loads(f.read_text())['checked']
 print(z)
if __name__=='__main__':main()


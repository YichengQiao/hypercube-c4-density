"""Cold-build the eight signed-integer chart contradictions and print their axioms."""
import argparse,hashlib,os,shutil,subprocess,tempfile,time
from audit import D,matrix
import gzip,json
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--lean",default="lean");ap.add_argument("--receipt",type=Path);a=ap.parse_args()
    lean=shutil.which(a.lean) or str(Path(a.lean).resolve());charts=json.loads(gzip.decompress((D/"periods.json.gz").read_bytes()))["charts"]
    version=subprocess.check_output([lean,"--version"],text=True).strip();assert "version 4.19.0," in version
    start=time.monotonic();out={"lean":version,"charts":{}}
    with tempfile.TemporaryDirectory(prefix="q8-period-proof-") as td:
        base=Path(td);env=dict(os.environ,LEAN_PATH=td)
        def run(cwd,args):
            v=subprocess.run([lean,"-j1","-DwarningAsError=true",*args],cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if v.returncode:raise ValueError(v.stdout)
            assert "sorryAx" not in v.stdout
            return v.stdout.strip()
        shutil.copyfile(D.parents[1]/"phase62/envelope/Farkas62.lean",base/"Farkas62.lean")
        out["generic"]=run(base,["-o","Farkas62.olean","Farkas62.lean"])
        for r in json.loads((D/"dual.json").read_bytes()):
            i=r["id"];s,_,p,_=charts[i];folder=base/f"case{i}";matrix(r,int(s,16),p,folder)
            name=f"PeriodCase{i}.lean"
            out["charts"][str(i)]={"axioms":run(folder,[str((folder/name).resolve())]),
                "digests":{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in folder.iterdir()}}
            print(i,out["charts"][str(i)]["axioms"],flush=True)
    out["wall_s"]=round(time.monotonic()-start,3)
    if a.receipt:a.receipt.write_text(json.dumps(out,indent=2)+"\n")
if __name__=="__main__":
    from pathlib import Path
    main()

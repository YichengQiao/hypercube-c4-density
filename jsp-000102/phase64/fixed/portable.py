"""Replay phase64's fixed-mask and census supplements in an empty temporary tree.

Every parent input is read as a tracked Git blob from the chosen public revision.
Only the three named stage-64 subtrees are staged from the current supplement.
"""
import argparse,gzip,hashlib,json,os,resource,shutil,subprocess as sp,sys,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
inputs=[
"proof/q6_recheck/drat-trim.c","verification/q8_odd_square_682.json",
"jsp-000102/phase56/decision-a/model.py","jsp-000102/phase56/decision-a/models.json",
"jsp-000102/phase57/spins/physical.py","jsp-000102/phase59/triads/decide.py",
"jsp-000102/phase59/triads/audit.py","jsp-000102/phase59/triads/independent-words.txt.gz",
"jsp-000102/phase61/shore/refute.py","jsp-000102/phase61/shore/compact.py","jsp-000102/phase61/shore/ProofRow.lean",
"jsp-000102/phase62/envelope/Farkas62.lean",
"jsp-000102/phase63/localproof/maxima.cpp",
"jsp-000102/phase63/nextfaces/high-five.json",
"jsp-000102/phase63/rank2/count.json","jsp-000102/phase63/rank2/dual-open.json.gz",
"jsp-000102/phase63/transfer/caps.txt","jsp-000102/phase63/nextfaces/remaining.json.gz",
"jsp-000102/phase63/nextfaces/union.json","jsp-000102/phase63/nextfaces/fullpilot/verify.py",
"jsp-000102/phase63/nextfaces/fullpilot/probe.py","jsp-000102/phase63/nextfaces/fullpilot/model.py",
"jsp-000102/phase63/shore/run.py","jsp-000102/phase63/shore/winlean.py"]
def do(pub,lean,record,rev,bridge):
    sha=lambda b:hashlib.sha256(b).hexdigest()
    rev=sp.check_output(["git","-C",pub,"rev-parse",rev+"^{commit}"],text=True).strip()
    with tempfile.TemporaryDirectory(prefix="fixed64-public-") as temp:
        root=Path(temp);parent={}
        for name in inputs:
            blob=sp.check_output(["git","-C",pub,"show",rev+":"+name])
            p=root/name;p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(blob);parent[name]=sha(blob)
        target=root/"jsp-000102/phase64";target.mkdir(exist_ok=True)
        for k in ("fixed","censuscheck"):
            shutil.copytree(D.parent/k,target/k,ignore=shutil.ignore_patterns("__pycache__","*.olean","portable.json"))
        c=target/"census";c.mkdir()
        for name in ("anchored131.txt.gz","anchored132.txt.gz","atlas131.json.gz","atlas132.json.gz","facet302.json"):
            shutil.copyfile(D.parent/"census"/name,c/name)
        l=str(Path(lean).resolve());stats={}
        commands=[("censuscheck",s,[]) for s in ("gluing.py","orbits.py","facet.py","group302.py")]
        commands.extend([("fixed","audit.py",[]),("fixed","replay.py",["--lean",l]),("fixed","coverage.py",[]),("fixed/lean","export.py",[])])
        if bridge:commands=[("fixed/lean","export.py",[])]
        for sub,s,args in commands:
            t=time.monotonic()
            r=sp.run([sys.executable,"-B",s,*args],cwd=target/sub,text=True,capture_output=True)
            if r.returncode:raise RuntimeError(r.stdout[-800:]+r.stderr[-2000:])
            stats[sub+"/"+s]=round(time.monotonic()-t,4);print(sub,s,stats[sub+"/"+s],flush=True)
        build=target/"fixed/lean/build.py";t=time.monotonic()
        if l.lower().endswith(".exe"):
            conv=lambda p:sp.check_output(["wslpath","-w",str(p)],text=True).strip()
            cmd=["python.exe","-B",conv(build),"--lean",conv(l)]
        else:cmd=[sys.executable,"-B",str(build),"--lean",l]
        p=sp.run(cmd,capture_output=True,text=True)
        if p.returncode:raise RuntimeError(p.stdout[-800:]+p.stderr[-2000:])
        stats["fixed/lean/build.py"]=round(time.monotonic()-t,4)
    result=dict(public_commit=rev,parent_blobs=parent,parent_bytes=sum(len(sp.check_output(["git","-C",pub,"show",rev+":"+n])) for n in inputs),
          verified_steps=list(stats),wall_seconds=stats)
    dest=D/("portable-bridge.json" if bridge else "portable.json")
    if record:dest.write_text(json.dumps(result,indent=1)+"\n")
    else:
        old=json.loads(dest.read_bytes());assert old["parent_blobs"]==parent and old["verified_steps"]==list(stats)
    print("verified public blobs",len(inputs),"steps",len(stats),flush=True)
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--public",type=Path,default=D.parents[2]);ap.add_argument("--rev",default="HEAD")
    ap.add_argument("--bridge",action="store_true");ap.add_argument("--lean",required=True);ap.add_argument("--record",action="store_true");a=ap.parse_args()
    do(str(a.public.resolve()),a.lean,a.record,a.rev,a.bridge)


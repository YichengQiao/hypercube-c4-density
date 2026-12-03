"""Physical check plus an isolated build of both Lean sources, with no inherited oleans."""
import argparse, collections, gzip, hashlib, json, os, shutil, subprocess, tempfile, time
from pathlib import Path
P=Path(__file__).resolve().parent
SRC=P.parent/'near248'

def geometry():
    charts=json.loads(gzip.decompress((SRC/'classes.json.gz').read_bytes()))
    cats=json.loads(gzip.decompress((SRC/'catalogue.json.gz').read_bytes()))['checked']
    records={}
    for i,g,n in cats['representatives']:
        H,columns,_=charts[i];sites={a for a in range(64) if int(H,16)>>a&1}
        per=[t for t in range(1,64) if {a^t for a in sites}==sites]
        assert len(sites)==12 and len(per)==1 and per[0].bit_count() in (5,6)
        slices=[sum(x>>q&1 for x in sites) for q in range(6)];assert slices==[6]*6
        if per[0].bit_count()==5:
            j=[j for j in range(6) if not per[0]>>j&1];assert len(j)==1 and columns[j[0]]==44
        w=int(g,16);lo=sum(w>>r&1 for r in range(0,384,2));hi=w.bit_count()-lo
        assert (lo,hi)==(124,124)
        if i not in records:records[i]=dict(id=i,mask=H,period=per[0],weight=per[0].bit_count(),orbits=0)
        records[i]['orbits']+=1
    return list(records.values())

def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',default='lean');p.add_argument('--record',action='store_true')
    args=p.parse_args();lean=shutil.which(args.lean)
    if not lean:raise SystemExit('Provide the Lean 4.19.0 executable via --lean.')
    lean=str(Path(lean).resolve());version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0,' in version,version
    group=geometry();print(group)
    sources=[SRC/'Atlas69.lean',P/'Balance69.lean']
    digests={s.name:hashlib.sha256(s.read_bytes()).hexdigest() for s in sources}
    logs=[];times=[]
    with tempfile.TemporaryDirectory() as td:
        for s in sources:shutil.copyfile(s,Path(td)/s.name)
        for s in sources:
            start=time.perf_counter()
            r=subprocess.run([lean,'-j1','-o',s.stem+'.olean',s.name],cwd=td,env={**os.environ,'LEAN_PATH':td},capture_output=True,text=True,timeout=60)
            assert r.returncode==0 and not r.stderr and 'sorryAx' not in r.stdout and 'ofReduceBool' not in r.stdout,(s,r.stdout,r.stderr)
            logs.extend(r.stdout.splitlines());times.append(round(time.perf_counter()-start,3))
    data=dict(physical=group,source_sha256=digests,printed_axioms=logs)
    f=P/'replay.json'
    if args.record:f.write_text(json.dumps(dict(checked=data,wall_seconds=times,toolchain=version),indent=1)+'\n')
    else:assert data==json.loads(f.read_bytes())['checked']
    print(*logs,sep='\n');print('isolated build wall times',times)
if __name__=='__main__':main()


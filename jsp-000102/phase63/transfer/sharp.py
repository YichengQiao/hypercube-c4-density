"""An attaining Q8 graph for the five-direction total at the exceptional mask."""
from pathlib import Path
import json,gzip,sys,argparse,hashlib,subprocess,tempfile,time,shutil
D=Path(__file__).resolve().parent
root=D.parents[2]
sys.path.insert(0,str(root/"verification"))
from verify import audit
def construct():
    local=18575904;layer=[575449528643266996328350,1157566327613710526070517]
    slots=[(x,x^(1<<k)) for k in range(5) for x in range(32) if x<(x^(1<<k))]
    out=[]
    for r,t in enumerate((7,20,18,1)):
        def v(x):return 32*r+(sum(((x>>j)&1)<<k for j,k in enumerate([0,4,1,2,3]))^t)
        out.extend((v(x),128+v(x)) for x in range(32) if not local>>x&1)
        for side,m in enumerate(layer):
            for i,(a,b) in enumerate(slots):
                if m>>i&1:out.append(tuple(sorted((128*side+v(a),128*side+v(b)))))
    return sorted(out)
def main(record):
    graph=construct();report=audit([list(e) for e in graph],8,512)
    assert len(graph)==len(set(graph))==512 and report["accepted"] and report["coordinate_faces_checked"]==1792
    counts=[sum((x^y)==1<<k for x,y in graph) for k in range(8)]
    assert sum(counts[:5])==424 and counts[5:]==[0,0,88]
    globalMask=sum(1<<x for x in range(128) if (x,x+128) not in graph)
    assert globalMask==int(json.loads(gzip.decompress((D/"periods.json.gz").read_bytes()))["charts"][2613][0],16)
    data="".join(f"{x} {y}\n" for x,y in graph).encode()
    word=sum(1<<(8*x+(x^y).bit_length()-1) for x,y in graph)
    if record:(D/"sharp512.edges").write_bytes(data)
    else:assert data==(D/"sharp512.edges").read_bytes()
    formal=D/"Sharp51263.lean"
    assert f"def word : Nat := {word}\n" in formal.read_text(encoding="utf8")
    print(counts,report["face_histogram_0_through_4"])
    return word
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--record",action="store_true");a.add_argument("--lean");o=a.parse_args();main(o.record)
    if o.lean:
        exe=shutil.which(o.lean) or str(Path(o.lean).resolve());src=D/"Sharp51263.lean"
        with tempfile.TemporaryDirectory() as t:
            shutil.copyfile(src,Path(t)/src.name);start=time.monotonic()
            version=subprocess.check_output([exe,"--version"],text=True).strip();assert "version 4.19.0," in version
            output=subprocess.check_output([exe,"-j1","-DwarningAsError=true",src.name],cwd=t,text=True).strip()
        row={"source":hashlib.sha256(src.read_bytes()).hexdigest(),"lean":version,"axioms":output}
        p=D/"sharp-kernel.json"
        if o.record:p.write_text(json.dumps(dict(checked=row,wall_s=round(time.monotonic()-start,3)),indent=2)+"\n")
        else:assert row==json.loads(p.read_bytes())["checked"]
        print(output)

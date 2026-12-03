import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from run import P,read_near,frame,join6,compose,check,packing,fill,encode,getcpu
from joint import bank

def main():
    cpu=getcpu();start=time.monotonic();full=json.loads(gzip.decompress((P/"orbit.json.gz").read_bytes()))["checked"]
    sample=int(sys.argv[sys.argv.index("--sample")+1]) if "--sample" in sys.argv else len(full["residual"])
    chosen=full["residual"][:sample];lines=[];near={}
    for idx,n,*raw in chosen:
        if idx not in near:near[idx]=read_near(full["representatives"][idx][0])
        (a,b),_=near[idx];lines.append([idx,full["geometry"]["H"],*bank(a),*bank(b),*raw])
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);(t/"input").write_text("".join(" ".join(map(str,r))+"\n" for r in lines))
        subprocess.run(["g++","-std=c++20","-O3",str(P/"covers.cpp"),"-o",str(t/"c")],check=True)
        subprocess.run([str(t/"c"),str(t/"input"),str(t/"out"),"200000"],check=True)
        out=[list(map(int,ln.split())) for ln in (t/"out").read_text().splitlines()]
    assert len(out)==len(lines) and all(r[0]==s[0] for r,s in zip(out,chosen))
    j=min(range(len(out)),key=lambda i:out[i][4])
    i,n,leaves,capped,mu,Z=out[j];assert Z.bit_count()==36
    f=join6(frame(chosen[j][2:8]),frame(chosen[j][8:14]),{x for x in range(64) if Z>>x&1})
    g=near[i][1];spots,mat=packing(f&g,7);assert len(mat)==mu
    whole=compose(g,f,spots);bad=compose(g,f,fill(f&g,spots) if len(spots)<85 else set(sorted(spots)[:85]))
    clean=check(whole,8);A=check(bad,8)
    assert clean["squares"][-1]==0 and sorted(A["direction"])==[85]*7+[88] and check(f,7)["squares"][4]==0
    stats=dict(configurations=len(out),nodes=sum(r[1] for r in out),far_cross_sets=sum(r[2] for r in out),
               capped=sum(r[3] for r in out),best_matching=mu,exact_minimum=mu if all(not r[3] for r in out) else None)
    print(stats,"CPU",round(getcpu()-cpu,3),flush=True)
    if len(out)!=len(full["residual"]):return
    for name,graph in [("new-clean.edges",whole),("new-A.edges",bad)]:
        raw="".join(f"{x} {y}\n" for x,y in sorted(graph)).encode()
        if "--record" in sys.argv:(P/name).write_bytes(raw)
        assert raw==(P/name).read_bytes()
    trace=dict(stats=stats,rows=out,witness_index=j,actual=clean,A=A)
    data=json.loads(json.dumps(trace));f=P/"controls.json.gz"
    if "--record" in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=data,cpu_seconds=round(getcpu()-cpu,3),wall_seconds=round(time.monotonic()-start,3)),separators=(",",":")).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(f.read_bytes()))["checked"]==data
if __name__=="__main__":main()

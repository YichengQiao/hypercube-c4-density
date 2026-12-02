"""Export and replay the fixed unsplit five-cube hole-mask refutation."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"shore"))
import run as shore
from encoder107 import HOLES as H,build,extend
from labels107 import labels

def digest(b):return sha256(b).hexdigest()

def verify(discover,lean,output):
    start=shore.cpu()
    cnf,n,edges,_,_=build()
    books=labels(cnf,edges,H,n)
    dim=("p cnf %d %d\n"%(n,len(cnf))+"".join(" ".join(map(str,row))+" 0\n" for row in cnf)).encode()
    path=HERE/"mask107.drat.gz"
    with tempfile.TemporaryDirectory(prefix="cube63-gate-") as tmp:
        wd=Path(tmp);checker=shore.checker(wd)
        (wd/"formula").write_bytes(dim)
        if discover:
            from pysat.solvers import Glucose4
            with Glucose4(bootstrap_with=cnf,with_proof=True) as s:
                s.conf_budget(200000); assert s.solve_limited() is False
                conflicts=s.accum_stats()["conflicts"]
                (wd/"proof").write_text("\n".join(s.get_proof())+"\n")
            shore.verified(wd,"-l","trim","-C")
            path.write_bytes(gzip.compress((wd/"trim").read_bytes(),compresslevel=9,mtime=0))
        proof=gzip.decompress(path.read_bytes());(wd/"proof").write_bytes(proof)
        shore.verified(wd)
        shore.verified(wd,"-L","trace.lrat")
        lr=(wd/"trace.lrat").read_bytes()
        packed=shore.compact(dim,lr)
        for key,data in packed.items():(wd/key).write_bytes(data)
        src=wd/"Mask107.lean"
        src.write_text((shore.UP/"ProofRow.lean").read_text().replace("Shore61.ProofRow","Fixed63.Mask107"))
        lm=shore.compiler(lean,src)
        assert "'Fixed63.Mask107.full_unsat'" in lm["output"] and 'sorryAx' not in lm["output"]
        raw=json.loads((HERE.parent/"transfer/dense107.json").read_bytes())["rows"][1][3]
        _,mask,a,b,c,x,y,z,*_=raw
        a=int(a)|int(b)<<32|int(c)<<64
        x=int(x)|int(y)<<32|int(z)<<64
        assert a.bit_count()+x.bit_count()==107
        layout=[(v+base,(v^1<<k)+base) for base in (0,16) for k in range(4) for v in range(16) if v<v^1<<k]+[(v,v+16) for v in range(16)]
        # Detect incorrect crossing polarity, layer order, or double counting.
        relabel=lambda m:sum(1<<i for i,e in enumerate(edges) if m>>layout.index(e)&1)
        assert extend(relabel(a),relabel(x),int(mask))
        if output:
            output.mkdir(parents=True,exist_ok=True)
            for key,data in {**packed,**books,src.name:src.read_bytes(),"physical.cnf":dim,"trim.drat":proof,
                             "physical.lrat":lr,**{name:(HERE/name).read_bytes() for name in ("LocalCaps63.lean","MaskBridge63.lean")}}.items():
                to=output/key
                if to.exists() and to.read_bytes()!=data:raise FileExistsError(to)
                to.write_bytes(data)
        fields=dict(variables=n,clauses=len(cnf),holes=H,threshold=107,full_sha256=digest(dim),
            proof_sha256=digest(proof),compressed_bytes=path.stat().st_size,archive_sha256=digest(path.read_bytes()),
            checker_sha256=checker,lrat_sha256=digest(lr),packed={k:digest(v) for k,v in packed.items()},
            theorem=lm["output"],positive_control_holes=int(mask),verified_edges=107)
        receipt=dict(checked=fields,cpu_s=round(shore.cpu()-start+(lm['cpu_s'] if lean.endswith('.exe') else 0),4),lean=lm,
                     lean_version=subprocess.check_output([lean,"--version"],text=True).strip())
        if discover:receipt["discovery_conflicts"]=conflicts
        return receipt

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--discover",action="store_true");p.add_argument("--lean",required=True)
    p.add_argument("--export",type=Path);p.add_argument("--record",action="store_true");a=p.parse_args()
    x=verify(a.discover,a.lean,a.export)
    path=HERE/("mask107-discovery.json" if a.discover else "mask107-replay.json")
    if a.record:path.write_text(json.dumps(x,indent=2)+"\n")
    else:assert x["checked"]==json.loads(path.read_bytes())["checked"]
    print(x["checked"]["variables"],x["checked"]["clauses"],x["checked"]["compressed_bytes"],x['cpu_s'],flush=True)


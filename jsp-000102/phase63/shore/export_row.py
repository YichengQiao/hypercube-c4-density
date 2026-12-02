"""Export one archived row as standard DIMACS, DRAT, LRAT and its Lean verification source."""
import argparse
import gzip
import json
from pathlib import Path
import tempfile
from zipfile import ZipFile
from run import GROUPS, HERE, UP,inputs,sha,checker,verified,check_geometry,parent,compact

def main(row,output):
    words,_=inputs()
    a,b=next((a,b) for a,b in GROUPS if a<=row<b)
    stem=f"part-{a:03d}-{b-1:03d}"
    data=json.loads((HERE/(stem+".json")).read_bytes())
    lcert=json.loads((HERE/(stem+"-lean.json")).read_bytes())["rows"][row-a]
    arc=HERE/(stem+".zip")
    assert data["archive_sha256"]==sha(arc.read_bytes())
    r=data["rows"][row-a]
    assert r["row"]==row and r["status"]=="UNSAT"
    c,dimacs=parent.model.model(row)
    geo=parent.independent.direct_checker()
    check_geometry(c,row,words[row],geo,*geo["geometry"]())
    assert sha(dimacs)==r["cnf_sha256"]==lcert["cnf_sha256"]
    with ZipFile(arc) as z:drat=gzip.decompress(z.read(f"{row}.drat.gz"))
    assert sha(drat)==r["proof_sha256"]==lcert["drat_sha256"]
    with tempfile.TemporaryDirectory(prefix="shore63-export-") as tmp:
        work=Path(tmp)
        assert checker(work)==data['checker_sha256']
        (work/"formula").write_bytes(dimacs);(work/"proof").write_bytes(drat)
        verified(work,"-L","trace.lrat")
        lr=(work/"trace.lrat").read_bytes()
    assert sha(lr)==lcert["lrat_sha256"]
    packed=compact(dimacs,lr)
    assert {k:sha(v) for k,v in packed.items()}==lcert["packed"]
    name=f"D3Row{row:04d}"
    source=(UP/"ProofRow.lean").read_text().replace("Shore61.ProofRow","Shore63."+name)
    files={"physical.cnf":dimacs,"proof.drat":drat,"trace.lrat":lr,**packed,name+".lean":source.encode()}
    output.mkdir(parents=True,exist_ok=True)
    for k,v in files.items():
        target=output/k
        if target.exists() and target.read_bytes()!=v:raise FileExistsError(target)
    for k,v in files.items():(output/k).write_bytes(v)
    print(row,sha(dimacs),sha(lr),sum(map(len,files.values())),name+".lean")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("row",type=int,choices=range(484));p.add_argument("directory",type=Path)
    a=p.parse_args();main(a.row,a.directory)


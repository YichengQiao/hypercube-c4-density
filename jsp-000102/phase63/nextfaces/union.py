"""Join the 53 local cuts, signed row certificates and complete fixed-mask formulas."""
from pathlib import Path
import gzip,json,argparse
D=Path(__file__).resolve().parent
def read(p):return json.loads(gzip.decompress(p.read_bytes()))
def main(record):
    forms=json.loads((D/"fullpilot/verified.json").read_bytes())
    origin=read(D.parent/"rank2/dual-open.json.gz")
    branch=[r for r in origin if r[0]==6];assert len(branch)==41
    raw=read(D/"weighted-open.json.gz");keys={(i,w):n for i,w,n in raw}
    fs={};proofs={}
    for p in sorted((D/"fullpilot").glob("pilot-*.json")):
        for row in json.loads(p.read_bytes())["rows"]:
            if row["status"]=="UNSAT":
                i=row["id"];fn=forms["rows"][str(i)]
                assert row["sha256"]==fn["dimacs"] and row["quotient_mask"]==branch[i][1]
                fs[(6,branch[i][1])]=branch[i][2];proofs[i]=fn["dimacs"]
    assert sorted(proofs)==sorted(forms["closed"])
    overlap=set(fs)-set(keys);outside=set(fs)&set(keys)
    out=[r for r in raw if (r[0],r[1]) not in fs]
    gs=json.loads((D.parent/"rank2/count.json").read_bytes())["checked"]["classes"]
    facts={"full_chart_proofs":len(fs),"already_excluded":sorted([[i,w] for i,w in overlap]),"new_after_prices":len(outside),
           "remaining_orbits":len(out),"remaining_labels":sum(n*gs[i]["spaces"] for i,w,n in out),
           "remaining_by_group":[sum(r[0]==i for r in out) for i in range(8)]}
    path=D/"remaining.json.gz";report=D/"union.json"
    if record:
        path.write_bytes(gzip.compress(json.dumps(out,separators=(",",":")).encode(),mtime=0))
        report.write_text(json.dumps(facts,indent=2)+"\n")
    else:assert facts==json.loads(report.read_bytes()) and out==read(path)
    print(facts)
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--record",action="store_true");main(a.parse_args().record)

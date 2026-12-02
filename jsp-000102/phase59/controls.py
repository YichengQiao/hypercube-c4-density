"""Replay the published 682-edge witness, one-square control and the new construction."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
PROJECT=HERE.parents[1]
audit=runpy.run_path(str(PROJECT/"verification/verify.py"))["audit"]
def main(record):
    result={}
    for label,path,count,cycles in [
        ("known682",PROJECT/"verification/q8_odd_square_682.json",682,0),
        ("one_square",HERE.parent/"phase57/layers/one-square.edges",683,1),
        ("attained680",HERE/"construction/winner.edges",680,0)]:
        data=path.read_bytes()
        edges=json.loads(data) if path.suffix==".json" else [list(map(int,r.split())) for r in data.splitlines()]
        r=audit(edges,8,count)
        assert r["accepted"]==(cycles==0) and r["coordinate_faces_checked"]==1792
        assert r["four_cycles_via_common_neighbors"]==r["face_histogram_0_through_4"][-1]==cycles
        assert r["distinct_unit_edges"]==count
        r["sha256"]=hashlib.sha256(data).hexdigest()
        result[label]=r
    out=HERE/"controls.json"
    if record:out.write_text(json.dumps(result,indent=2)+"\n")
    else:assert json.loads(out.read_bytes())==json.loads(json.dumps(result))
    print([(key,r["distinct_unit_edges"],r["four_cycles_via_common_neighbors"],r["accepted"]) for key,r in result.items()])
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--record",action="store_true");main(ap.parse_args().record)


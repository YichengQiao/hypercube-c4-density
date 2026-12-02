"""Test a block of the 179 local masks at the 107-edge threshold."""
from pathlib import Path
import argparse,json,sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/"transfer"))
from dense5 import test
def main():
    ap=argparse.ArgumentParser();ap.add_argument("start",type=int);ap.add_argument("end",type=int);a=ap.parse_args()
    masks=json.loads((D/"local10.json").read_bytes())
    assert 0<=a.start<a.end<=len(masks)
    out=test([r[1] for r in masks[a.start:a.end]],[107],0)
    for r in out["rows"]:
        if r[-1][0]=="NONE":assert int(r[-1][1])==105342
    path=D/f"price10-{a.start}-{a.end}.json";path.write_text(json.dumps(out,separators=(",",":"))+"\n")
if __name__=="__main__":main()

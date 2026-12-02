"""Write compact physical mask inputs for the parallel-face Lean computation."""
from audit import D,caps
import argparse,json,gzip
def files():
    chart=json.loads(gzip.decompress((D/"periods.json.gz").read_bytes()))["charts"]
    screen=json.loads((D/"screen.json").read_bytes())["rows"]
    rows=[" ".join(map(str,(int(w,16),a if d else 0))) for (w,*_),(d,a,b) in zip(chart,screen)]
    return {"charts.txt":"\n".join(rows)+"\n","caps.txt":"\n".join(" ".join(map(str,caps(d))) for d in [1,2,3,4])+"\n"}
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--record",action="store_true");a=ap.parse_args()
    for f,value in files().items():
        if a.record:(D/f).write_bytes(value.encode())
        else:assert (D/f).read_bytes()==value.encode()

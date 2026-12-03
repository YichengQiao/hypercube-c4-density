"""Release every edge in two directions, keeping only six horizontal directions fixed."""
import json
import sys
from pathlib import Path
from verify import decode,packing
HERE=Path(__file__).resolve().parent

def slices(g,d):
    def drop(x):return ((x>>(d+1))<<d)|(x&((1<<d)-1))
    return [{(drop(x),drop(y)) for x,y in g if (x>>d&1)==(y>>d&1)==s} for s in (0,1)]

def main():
    result={}
    for k,c in sorted(json.loads((HERE/"search.json").read_bytes())["checked"]["best"].items()):
        a,b=map(decode,[c["left"],c["right"]]);rows=[]
        for d in range(7):
            a0,a1=slices(a,d);b0,b1=slices(b,d)
            ca=len(a)-len(a0)-len(a1);cb=len(b)-len(b0)-len(b1)
            bounds=[len(packing(h,6)[0]) for h in (a0&a1,b0&b1,a0&b0,a1&b1)]
            rows.append([d,ca,cb,*bounds])
        result[k]=rows
    # On the single remaining (control,axis 1) board all four individual
    # maxima are forced. Find sites whose deletion reduces each independence number.
    control=json.loads((HERE/"search.json").read_bytes())["checked"]["best"]["0-0"]
    a,b=decode(control["left"]),decode(control["right"])
    a0,a1=slices(a,1);b0,b1=slices(b,1)
    always=[]
    for h in (a0&a1,b0&b1,a0&b0,a1&b1):
        cap=len(packing(h,6)[0])
        always.append([v for v in range(64) if 63-len(packing({e for e in h if v not in e},6)[1])<cap])
    forcing=sorted(set.intersection(*(set(xs) for xs in always)))
    fname=HERE/"fibres.json"
    proof=dict(rows=result,each=always,all_four=forcing)
    if "--record" in sys.argv:fname.write_text(json.dumps(proof,indent=1)+"\n")
    else:assert proof==json.loads(fname.read_bytes())
    for k,v in result.items():print(k,[(t[0],t[-2]+t[-1]) for t in v])
    print("common forced square sites",forcing)
if __name__=="__main__":main()

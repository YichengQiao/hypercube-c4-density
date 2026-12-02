"""Check the 127 parallel-face inequalities on the period-three heavy masks."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import gzip,json,time,argparse
HERE=Path(__file__).resolve().parent
def entries():
    from local import orbits,geom
    import array
    caps={}
    for d in (2,3,4):
        if d==2:
            caps[d]=[4]+[6]*15
        else:
            vals={m:v[0] for m,v,_ in json.loads((HERE/f"d{d}.json").read_bytes())["rows"]}
            orb=orbits(d)
            caps[d]=[vals[orb[x]] for x in range(1<<(1<<d))]
    return caps
def faces():
    result=[]
    for d in (1,2,3,4):
        for dims in combinations(range(7),d):
            dirs=sum(1<<i for i in dims)
            shifts=[sum(1<<k for i,k in enumerate(dims) if z>>i&1) for z in range(1<<d)]
            result.append((d,dirs,[[x|s for s in shifts] for x in range(128) if not x&dirs]))
    return result
def main(record):
    begin=time.process_time();data=json.loads(gzip.decompress((HERE/"periods.json.gz").read_bytes()))
    caps=entries();caps[1]=[1,2,2,2]
    allfaces=faces();out=[];classes=Counter();label=Counter()
    for idx,(hexmask,sz,h,a) in enumerate(data["charts"]):
        m=int(hexmask,16);bits=[(m>>i)&1 for i in range(128)];best=(999,0)
        for d,dirs,group in allfaces:
            total=sum(caps[d][sum(bits[v]<<i for i,v in enumerate(row))] for row in group)
            if total<85*d:
                tag=d;break
            best=min(best,(total-85*d,dirs))
        else:tag=0;dirs=best[1];total=best[0]
        classes[tag]+=1;label[tag]+=sz
        out.append([tag,dirs,total])
    result={"counts":sorted(classes.items()),"labelled":sorted(label.items()),"rows":out}
    path=HERE/"screen.json"
    if record:path.write_text(json.dumps(result,separators=(",",":"))+"\n")
    else:assert json.loads(path.read_bytes())==json.loads(json.dumps(result))
    print("classification",sorted(classes.items()),"labels",sorted(label.items()),"CPU",round(time.process_time()-begin,3))
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");main(p.parse_args().record)

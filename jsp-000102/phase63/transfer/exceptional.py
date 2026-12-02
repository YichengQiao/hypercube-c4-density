"""Check the four physical Q5 subcubes used for the final periodic A chart."""
from pathlib import Path
from itertools import permutations,combinations
import gzip,json
D=Path(__file__).resolve().parent
def embeddings(q):
    xs=[x for x in range(32) if q>>x&1];out={}
    for p in permutations(range(5)):
        ys=[sum(((x>>j)&1)<<k for j,k in enumerate(p)) for x in xs]
        for t in range(32):out.setdefault(sum(1<<(x^t) for x in ys),(p,t))
    return out
def result():
    ms,mult,group,cosets=json.loads(gzip.decompress((D/"periods.json.gz").read_bytes()))["charts"][2613];m=int(ms,16)
    q=18575904;conjugate=embeddings(q);valid=[]
    for ds in combinations(range(7),5):
        a=sum(1<<j for j in ds)
        vs=[[r|sum(((x>>j)&1)<<k for j,k in enumerate(ds)) for x in range(32)] for r in range(128) if r&a==0]
        masks=[sum(((m>>v)&1)<<i for i,v in enumerate(row)) for row in vs]
        if all(s in conjugate for s in masks):
            valid.append(dict(axes=ds,bases=[v[0] for v in vs],masks=masks,
                              isometries=[conjugate[s] for s in masks]))
    assert valid and len(conjugate)==960
    return dict(chart=2613,mask=ms,translation_group=group,multiplicity=mult,local_mask=q,valid=valid)
if __name__=="__main__":
    import argparse
    a=argparse.ArgumentParser();a.add_argument("--record",action="store_true");opts=a.parse_args();v=result()
    data=json.dumps(v,separators=(",",":"))+"\n";p=D/"exceptional.json"
    if opts.record:p.write_text(data)
    else:assert p.read_text()==data
    print("orientations",len(v["valid"]),v["valid"][0],"425 > 4*106")

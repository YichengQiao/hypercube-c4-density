"""Independent maximal-pair occupancy enumeration and geometric orbit transport."""
from tables import *
from itertools import permutations
def move(m,mapping):
    return sum(1<<mapping[i] for i in range(len(mapping)) if m>>i&1)
def audit(t,wd):
    group=[]
    for p in permutations(range(4)):
        for shift in range(16):
            points=[shift^sum((x>>j&1)<<p[j] for j in range(4)) for x in range(16)]
            edges=[LOCAL.index(tuple(sorted((points[x],points[y])))) for x,y in LOCAL]
            group.append((points,edges))
    cap={m:c for *_,cuts in rows().values() for _,ms,cs in cuts for m,c in zip(ms,cs)}
    orbit={m:min(range(384),key=lambda j:move(m,group[j][0])) for m in t}
    canon={m:move(m,group[r][0]) for m,r in orbit.items()}
    reps={k:cap[m] for m,k in canon.items()}
    sp.run(["g++","-O3","-march=native","-std=c++20",str(d/"paircheck.cpp"),"-o",str(wd/"pairs")],capture_output=True,check=True)
    out=iter(sp.check_output([wd/"pairs"],input="".join(f"{k} {c}\n" for k,c in sorted(reps.items())).encode()).splitlines())
    expected={}
    for k in sorted(reps):
        h,n=map(int,next(out).split());assert h==k
        expected[k]=set(tuple(map(int,next(out).split())) for _ in range(n))
        assert len(expected[k])==n
    assert next(out,None) is None
    for m,rep in canon.items():
        edges=group[orbit[m]][1]
        assert {(move(lo,edges),move(hi,edges)) for lo,hi in t[m]}==expected[rep]
    return dict(local_masks=len(t),isometry_classes=len(reps),canonical_pattern_counts={m:len(p) for m,p in expected.items()})
if __name__=="__main__":
    from solve import first,cert
    import sys
    timer=cert.cpu()
    with tempfile.TemporaryDirectory() as s:obj=audit(first("audit"),Path(s))
    out=dict(checked=obj,cpu_s=round(cert.cpu()-timer,3),peak_KiB=cert.rss());f=d/"pairs.json"
    if "--record" in sys.argv:f.write_text(json.dumps(out,indent=1)+"\n")
    else:assert json.loads(json.dumps(obj))==json.loads(f.read_bytes())["checked"]
    print(out,flush=True)

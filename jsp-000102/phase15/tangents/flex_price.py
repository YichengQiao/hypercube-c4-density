"""Price rational rank-one witnesses in the exact four-cube oracle at dyadic scale."""
from price_flags import BASE,HERE,JSP,Path,TemporaryDirectory,UNIT,exact,fit,read,sha256,subprocess,validate
from fractions import Fraction as F
import argparse
import json
import resource
import time


def scan():
    original=(BASE/"exact_scan.cpp").read_text()
    src=original
    # The previous oracle implements the same 32 oriented-root masks and 48
    # vertex pairings. Preserve its geometry and widen the rational fee tables.
    changes=[("const Wide unit=Wide(1)<<56","const Wide unit=Wide(1)<<24"),
             ("std::array<i64,1024>","std::array<Wide,1024>"),("std::array<i64,256>","std::array<Wide,256>"),
             ("i64 charge=0","Wide charge=0"),("v>=-128 && v<=128","v>=-8388608 && v<=8388608"),
             ("+=2*weight*z[","+=Wide(2)*weight*z["),("+=weight*z[canonical","+=Wide(weight)*z[canonical")]
    for a,b in changes:
        assert src.count(a)==(2 if a.startswith("v>=") else 1),a
        src=src.replace(a,b)
    fees,den,*_=exact.joint.table(JSP/"phase12/faceprice/lp-witness.json")
    old=read(JSP/"phase13/structure/joint.json");w=read(HERE/"flex-witness.json")
    assert w["grid"]==65536 and not old["simple"] and len(w["vectors"])==67
    e=[[r[0],r[1],*z,r[-1]] for r,z in zip(old["cubic"],w["vectors"][:59],strict=True)]
    v=[[r[0],*z] for r,z in zip(old["vertex"],w["vectors"][59:],strict=True)]
    size=(sum(384*row[-1]*max(abs(x) for x in row[2:-1])**2 for row in e)
          +sum(48*row[0]*max(abs(x) for x in row[1:])**2 for row in v))<<24
    assert size+8*max(abs(x) for x in fees if x is not None)<2**125
    mask=JSP/"baseline/source/research_asymptotic_20261031/baseline/full_masks.bin"
    assert sha256(mask.read_bytes()).hexdigest()==exact.joint.MASK_HASH
    with TemporaryDirectory() as d:
        d=Path(d);(d/"price.cpp").write_text(src)
        subprocess.run(["g++","-O3","-std=c++20",d/"price.cpp","-o",d/"scan"],check=True)
        (d/"fee").write_text("\n".join("x" if x is None else str(x) for x in fees))
        cfg=[[0]*5,[0],[len(e)],*e,[len(v)],*v]
        (d/"cfg").write_text("\n".join(" ".join(map(str,row)) for row in cfg))
        raw=subprocess.check_output([d/"scan",mask,d/"fee",d/"cfg","--profiles"],text=True)
    rows=[]
    for line in raw.splitlines():
        if line.startswith("H "):
            _,key,value=line.split();h=[(int(key)>>(5*j))&31 for j in range(5)]
            assert sum(h)==16;rows.append([*h,value])
    assert len(rows)==828
    return rows


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--save",action="store_true");p.add_argument("--fit",action="store_true");a=p.parse_args()
    start=time.process_time();wall=time.perf_counter()
    rows=scan();rp=HERE/"flex-profiles.json";wp=HERE/"flex-degree.json";fp=HERE/"flex-checked.json"
    if a.save:rp.write_text(json.dumps(rows,separators=(",",":"))+"\n")
    else:assert read(rp)==rows
    tariff=read(HERE.parent/"price/credit.json")["checked"]["slope"]
    if a.fit:
        candidates=[fit(rows),read(HERE/"flex-witness.json")["degree"]]
        c=min(candidates,key=lambda c:F(validate(rows,c,tariff)["upper"]))
        wp.write_text(json.dumps(c)+"\n")
    result=validate(rows,read(wp),tariff)
    if a.save:fp.write_text(json.dumps(result,indent=2)+"\n")
    else:assert result==read(fp)
    ru=resource.getrusage(resource.RUSAGE_CHILDREN)
    print(result["decimal"],result["gain_over_phase14"],"CPU",time.process_time()-start+ru.ru_utime+ru.ru_stime,
          "wall",time.perf_counter()-wall,"peak",ru.ru_maxrss)

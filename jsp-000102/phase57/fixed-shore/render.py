"""Translate claimed packing indices back into cube faces and verify them on physical edges."""
from pathlib import Path
from itertools import combinations
import json
here=Path(__file__).resolve().parent
pairs=[tuple(map(int,line.split())) for line in (here.parent/"layers/one-square.edges").read_text().splitlines()]
assert len(set(pairs))==len(pairs)==683
def code(a,b):
    assert (a^b).bit_count()==1
    return 8*min(a,b)+(a^b).bit_length()-1
def mask(ls):
    return sum(1<<v for v in set(ls))
seed=mask(code(a,b) for a,b in pairs)
pack=[];spare=[];drops=[]
for rec in json.loads((here/"packing.json").read_text(encoding="utf-8-sig"))["cases"]:
    s=rec["side"]
    current={(x%128,y%128) for x,y in pairs if x//128==y//128==s}
    verts={x for x,y in pairs if x^y==128}
    assert len(current)==299 and len(verts)==85
    eligible={(x,x|1<<i) for x in range(128) for i in range(7) if not x>>i&1
              if (x,x|1<<i) not in current or not {x,x|1<<i}<=verts}
    squares=[]
    for x in range(128):
        for j,i in combinations(range(7),2):
            if x&((1<<i)|(1<<j)):continue
            a=x|1<<i;b=x|1<<j;c=a|b
            sides={(x,a),(x,b),(a,c),(b,c)}
            if sides<=eligible:squares.append((x,i,j,sides))
    chosen=[squares[k] for k in rec["chosen"]]
    used=set().union(*(f[-1] for f in chosen))
    assert len(chosen)==59 and len(used)==236 and len(eligible-used)==121
    shift=128*(1-s)
    pack.append(mask(8*(8*(x+shift)+i)+j for x,i,j,_ in chosen))
    spare.append(mask(code(x+shift,y+shift) for x,y in eligible-used))
    bad={(x,y) for x,y in pairs if x//128==y//128==1-s and (x%128,y%128) not in eligible}
    assert len(bad)==1
    drops.append(code(*bad.pop()))
out=["import TargetWedge","namespace Shore57","open Wedge56 Target56","def seed : Graph := fun e => "+hex(seed)+".testBit e"]
for name,data in [("packMask",pack),("looseMask",spare),("removed",drops)]:
    out.append(f"def {name} (upper : Bool) : Nat := if upper then {hex(data[1])} else {hex(data[0])}")
out += ["end Shore57",""]
(here/"ShoreData.lean").write_text("\n".join(out).replace("=> 0x","=> (0x").replace(".testBit e",":Nat).testBit e"),encoding="utf8")


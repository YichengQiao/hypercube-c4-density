"""Independent cube census and signed downward closures on the stored physical graphs."""
import argparse
from itertools import combinations
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent
def measure(path):
    original=[tuple(map(int,line.split())) for line in path.read_text().splitlines() if line.strip()]
    es={tuple(sorted(e)) for e in original}
    assert len(es)==len(original) and all(0<=x<y<256 and (x^y).bit_count()==1 for x,y in es)
    degrees=[0]*256;axes=[0]*8
    for x,y in es:
        degrees[x]+=1;degrees[y]+=1;axes[(x^y).bit_length()-1]+=1
    squares=sum(all(e in es for e in ((x,x|1<<i),(x,x|1<<j),(x|1<<i,x|1<<i|1<<j),(x|1<<j,x|1<<i|1<<j)))
                for x in range(256) for i,j in combinations(range(8),2) if not x&((1<<i)|(1<<j)))
    result=[]
    for axis,n in enumerate(axes):
        light=[k for k in range(8) if k!=axis]
        points={sum((x>>j&1)<<k for k,j in enumerate(light)) for x in range(256)
                if not x>>axis&1 and (x,x|1<<axis) not in es}
        assert len(points)==128-n
        bonus=[]
        for s in range(128):
            down={x^s for x in points}
            for j in range(7):down.update({x&~(1<<j) for x in down})
            bonus.append(len(down)-len(points))
        result.append(min(bonus))
    return {"edges":len(es),"squares":squares,"directions":axes,"min_extra_by_axis":result,
            "full_vertices":degrees.count(8),"adjacent_full_pairs":sum(degrees[x]==degrees[y]==8 for x,y in es)}
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");a=p.parse_args()
    graphdir=HERE.parent/"layers"
    out={path.name:measure(path) for path in sorted(graphdir.glob("*.edges"))}
    dest=HERE/"observations.json"
    if a.record:dest.write_text(json.dumps(out,indent=2)+"\n")
    else:assert out==json.loads(dest.read_bytes())
    for name,res in out.items():
        print(name,res["edges"],res["squares"],res["full_vertices"],res["min_extra_by_axis"])

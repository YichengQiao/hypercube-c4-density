"""Root a distinguished dense six-face without imposing symmetry on the physical graph."""
from itertools import combinations,permutations
from pathlib import Path
import argparse,json,time

HERE=Path(__file__).resolve().parent
PAIRS=list(combinations(range(7),2))
def labeling(p,m):
    return sum(1<<PAIRS.index(tuple(sorted((p[i],p[j])))) for k,(i,j) in enumerate(PAIRS)
               if ((m>>k)&1)==(p[i]<p[j]))
def partition(domain,actions):
    available=set(domain);groups=[]
    while available:
        v=min(available);orbit=sorted({f[v] for f in actions})
        assert set(orbit)<=available
        available.difference_update(orbit)
        groups.append(orbit)
    return groups
def main(record):
    start=time.process_time()
    families=json.loads((HERE.parents[1]/"phase59/global-cases/branches.json").read_bytes())["regular"]
    results=[]
    for i,row in enumerate(families):
        m=row["mask"]
        autos=[p for p in permutations(range(7)) if labeling(p,m)==m]
        assert len(autos)*row["orbit"]==5040
        root_edges=[{e:tuple(sorted((p[e[0]],p[e[1]]))) for e in PAIRS} for p in autos]
        result=dict(chart=i,mask=m,symmetries=len(autos),
                    light_coordinate_orbits=partition(range(7),autos),
                    dense_face_orbits=partition(PAIRS,root_edges))
        results.append(result)
    path=HERE/"roots.json"
    if record:path.write_text(json.dumps(results,indent=2)+"\n")
    else:assert json.loads(path.read_bytes())==json.loads(json.dumps(results))
    print([(r["chart"],r["mask"],r["symmetries"],len(r["light_coordinate_orbits"]),len(r["dense_face_orbits"])) for r in results],round(time.process_time()-start,3))
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");main(p.parse_args().record)


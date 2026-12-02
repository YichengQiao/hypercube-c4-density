"""Enumerate the fixed physical shore without any catalogue of upper repairs."""
import argparse
from itertools import combinations,permutations
import json
from pathlib import Path
import time
import far

HERE=Path(__file__).resolve().parent
def sparse_degree(es):
    deg={}
    for e in es:
        for v in far.ep(e):deg[v]=deg.get(v,0)+1
    return deg
def labelled(d):
    t=(1<<(d+1))-2
    cut=far.star(0)^far.star(1)^far.star(t)
    outside=set(far.EDGES)-cut
    found=set()
    for included in (7,8):
        for w in combinations(sorted(cut),included):
            # Each edge of the cut is incident to exactly one shore vertex.
            # Every minimum 8-edge repair has degree at most three there.
            degrees=sparse_degree(w)
            if max(degrees.values())>3:continue
            parity=far.delta(w)
            if included==8:
                if parity.bit_count()==28:found.add(w)
                continue
            hit=(parity.bit_count()+6-28)//2
            if not 0<=hit<=6:continue
            if hit:
                candidates=outside & set().union(*(far.ADJ[e] for e in w))
            else:candidates=outside
            for e in candidates:
                if (far.MASK[e]&parity).bit_count()!=hit:continue
                if any(degrees.get(v,0)>=3 for v in far.ep(e)):continue
                found.add(tuple(sorted((*w,e))))
    return found
def images(d,representatives):
    t=(1<<(d+1))-2
    res=set()
    for vm,p in far.maps(1,t,t):
        for w in representatives:
            es=[]
            for e in w:
                x,y=far.ep(e);es.append(8*min(vm[x],vm[y])+p[e%8])
            res.add(tuple(sorted(es)))
    return res
def main(d,record):
    start=time.process_time()
    found=labelled(d)
    _,representatives,_=far.upper_representatives(d)
    predicted=images(d,representatives)
    assert predicted==found, (len(found),len(predicted),len(found-predicted),len(predicted-found))
    result={"d":d,"fixed_shore_labelled_upper":len(found),"upper_orbits":len(representatives)}
    path=HERE/f"fixed-{d}.json"
    if record:path.write_text(json.dumps(result,indent=2)+"\n")
    else:assert json.loads(path.read_bytes())==result
    print(result,"CPU",round(time.process_time()-start,3),flush=True)
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("d",type=int,choices=range(2,7));ap.add_argument("--record",action="store_true")
    args=ap.parse_args();main(args.d,args.record)


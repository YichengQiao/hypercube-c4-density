"""Enumerate the covering charts of the unrestricted eight-axis profile A."""
from collections import deque
from itertools import combinations
import argparse
import json
from pathlib import Path
import time

HERE=Path(__file__).resolve().parent
PAIRS=list(combinations(range(7),2))
def moves():
    trans=[]
    for a in range(6):
        p=list(range(7));p[a],p[a+1]=p[a+1],p[a]
        ids=[PAIRS.index(tuple(sorted((p[i],p[j])))) for i,j in PAIRS]
        # Images of 7-bit chunks avoid materializing a table on all 2^21 masks.
        lut=[[sum(((val>>t)&1)<<ids[start+t] for t in range(7)) for val in range(128)] for start in (0,7,14)]
        flip=sum(1<<ids[k] for k,(i,j) in enumerate(PAIRS) if p[i]>p[j])
        trans.append((lut,flip))
    return trans
def orbits(valid,directed):
    todo=set(valid);out=[];trans=moves()
    for rep in sorted(valid):
        if rep not in todo:continue
        q=deque([rep]);todo.remove(rep);n=0
        while q:
            v=q.pop();n+=1
            for lut,flip in trans:
                image=lut[0][v&127]|lut[1][(v>>7)&127]|lut[2][v>>14]
                if directed:image^=flip
                assert image in valid
                if image in todo:
                    todo.remove(image);q.append(image)
        out.append(dict(mask=rep,orbit=n))
    assert not todo and sum(r["orbit"] for r in out)==len(valid)
    return out
def build():
    hot={sum(1<<k for k in ix) for ix in combinations(range(21),7)}
    first=[sum(1<<k for k,(i,j) in enumerate(PAIRS) if i==a) for a in range(7)]
    last=[sum(1<<k for k,(i,j) in enumerate(PAIRS) if j==a) for a in range(7)]
    mask=(1<<21)-1
    reg={v for v in range(1<<21) if all((v&x).bit_count()+((mask^v)&y).bit_count()==3 for x,y in zip(first,last))}
    assert len(hot)==116280 and len(reg)==2640
    return {"seven_faces":orbits(hot,False),"regular":orbits(reg,True)}
def main(record):
    t=time.process_time();result=build();out=HERE/"branches.json"
    if record:out.write_text(json.dumps(result,indent=2)+"\n")
    else:assert json.loads(out.read_bytes())==result
    print("chart counts",{k:len(v) for k,v in result.items()},"CPU",round(time.process_time()-t,3))
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--record",action="store_true");main(ap.parse_args().record)


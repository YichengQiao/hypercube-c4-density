"""Recover the full B6 orbits of the balanced near-hole boards and the isometries."""
import argparse,itertools,json,time
from pathlib import Path
D=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');a=p.parse_args()
    t=time.process_time();rows=json.loads((D.parent/'joint/physical.json').read_bytes())
    cs=json.loads((D/'prisms.json').read_bytes())['checked']['rows']
    last={int(x['holes']) for x,c in zip(rows,cs) if c is None}
    assert all(x['degrees']==[41]*6 for x,c in zip(rows,cs) if c is None)
    ret=[]
    while last:
        rep=min(last);data={};pts=[v for v in range(64) if rep>>v&1]
        for perm in itertools.permutations(range(6)):
            images=[sum((x>>i&1)<<j for i,j in enumerate(perm)) for x in pts]
            for shift in range(64):
                out=sum(1<<(v^shift) for v in images)
                if out in last and out not in data:data[out]=[perm,shift]
        last-=data.keys();ret.append(dict(rep=hex(rep),images={hex(k):v for k,v in sorted(data.items())}))
    r=json.loads(json.dumps(ret));out=D/'last.json'
    if a.record:out.write_text(json.dumps(dict(checked=r,cpu_s=time.process_time()-t),indent=1)+'\n')
    else:assert json.loads(out.read_bytes())['checked']==r
    print([(x['rep'],len(x['images'])) for x in r])
if __name__=='__main__':main()

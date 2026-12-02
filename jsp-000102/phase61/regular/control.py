"""Direct physical check of a surviving three-unate heavy-position factor."""
from itertools import combinations,product
import json
from pathlib import Path
import argparse

HERE=Path(__file__).resolve().parent
def run():
    word=int('000f00370700ff003700551100ff0001',16)
    M={v for v in range(128) if word>>v&1}
    axis_faces=[[sum((v>>i&1)==int(side) for v in M) for side in (0,1)] for i in range(7)]
    unate=[]
    for i in range(7):
        changes={int(v in M)-int((v^(1<<i)) in M) for v in range(128) if not v>>i&1}
        if not {-1,1}<=changes:unate.append(i)
    assert len(M)==40 and unate==[0,1,2] and all(tuple(sorted(row)) in ((15,25),(20,20)) for row in axis_faces)
    hist={}
    for t,(i,j) in enumerate(combinations(range(7),2)):
        arrow=(17976>>t)&1
        for a,b in product(range(2),repeat=2):
            points={v for v in range(128) if v>>i&1==a and v>>j&1==b}
            E=[(v,v^(1<<k)) for v in points for k in range(7) if k not in (i,j) and not v>>k&1]
            assert len(points)==32 and len(E)==80
            n=len(points&M)
            physical_upper=(32-n)+sum(1+int(x in M or y in M) for x,y in E)
            plane_upper=2*56+32-n
            want=128+int(a==arrow and b!=arrow)
            slack=min(physical_upper,plane_upper)-want
            assert slack>=0
            hist[slack]=hist.get(slack,0)+1
    return {'word_hex':format(word,'032x'),'margins':axis_faces,'unate':unate,'chart':17976,
            'joint_capacity_slack_histogram':{str(i):hist[i] for i in sorted(hist)}}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true')
    args=ap.parse_args();result=run();p=HERE/'control.json'
    if args.record:p.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result==json.loads(p.read_bytes())
    print('relaxation control',result)


"""The maximum size of a six-cube with a specified full vertex is exactly 130."""
from collections import Counter
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import json,gzip,time,sys
D=Path(__file__).resolve().parent;J=D.parents[1]
def main(save):
    start=time.process_time()
    hist=Counter();control=None;inputs={}
    for n in (132,131):
        f=J/f'phase64/census/atlas{n}.json.gz';inputs[str(n)]=sha256(f.read_bytes()).hexdigest()
        for j,row in enumerate(json.loads(gzip.decompress(f.read_bytes()))['graphs']):
            ds=[sum((row[k]>>((x&((1<<k)-1))|((x>>(k+1))<<k)))&1 for k in range(6)) for x in range(64)]
            assert sum(ds)==2*n and max(ds)==5
            hist[n,min(ds),max(ds)]+=1
            if control:continue
            E={tuple(sorted((x,x^(1<<i)))) for x in range(64) for i in range(6) if
                row[i]>>((x&((1<<i)-1))|((x>>(i+1))<<i))&1}
            for x in range(64):
                if ds[x]!=5:continue
                i=next(i for i in range(6) if tuple(sorted((x,x^(1<<i)))) not in E)
                y=x^(1<<i);kill=set()
                for b in range(6):
                    if b==i:continue
                    s=x^(1<<b);t=y^(1<<b)
                    edges={tuple(sorted(e)) for e in [(x,s),(s,t),(t,y)]}
                    if edges<=E:kill.add(tuple(sorted((s,t))))
                if n+1-len(kill)!=130:continue
                G=E-kill|{tuple(sorted((x,y)))}
                assert len(G)==130 and all(tuple(sorted((x,x^(1<<k)))) in G for k in range(6))
                sq=0
                for a,b in combinations(range(6),2):
                    for v in range(64):
                        if v&((1<<a)|(1<<b)):continue
                        z=v^(1<<a);t=v^(1<<b);u=z^(1<<b);sq+=1
                        assert not {(v,z),(v,t),(z,u),(t,u)}<=G
                assert sq==240
                control=dict(progenitor=[n,j],full_vertex=x,edges=sorted(G),squares_checked=sq)
                break
    assert control is not None
    data=json.loads(json.dumps(dict(input_hashes=inputs,histogram=[[*k,v] for k,v in sorted(hist.items())],control=control)))
    p=D/'center.json'
    if save:p.write_text(json.dumps(dict(checked=data,cpu=round(time.process_time()-start,4)),separators=(',',':'))+'\n')
    else:assert json.loads(p.read_bytes())['checked']==data
    print(data['histogram'],control['progenitor'],control['full_vertex'],round(time.process_time()-start,3))
if __name__=='__main__':main('--record' in sys.argv)


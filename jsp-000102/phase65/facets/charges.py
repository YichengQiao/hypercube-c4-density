"""Charge the actual fourteen six-faces of each marked 302-edge board, by shore."""
from pathlib import Path
from collections import Counter
from math import comb
from itertools import combinations, product
import hashlib, json, sys, time
ROOT=Path(__file__).resolve().parent
SOURCE=ROOT.parents[1]/'phase64/census/facet302.json'

def enumerate_faces(words):
    edges=set()
    for i,word in enumerate(words[:7]):
        addr=[v for v in range(128) if not v>>i&1]
        edges.update((v,v^(1<<i)) for j,v in enumerate(addr) if word>>j&1)
    def neighbors(v):
        return {u if v==w else w for u,w in edges if v in (u,w)}
    adj=[neighbors(v) for v in range(128)]
    assert len(edges)==302 and all(len(adj[x]&adj[y])<=1 for x,y in combinations(range(128),2))
    assert max(map(len,adj))<=6
    costs=[]
    for parity in range(2):
        rows=[]
        for i,b in product(range(7),range(2)):
            vs={v for v in range(128) if v>>i&1==b and v.bit_count()%2==parity}
            ds=[sum(u>>i&1==b for u in adj[v]) for v in vs]
            s=sum(comb(d,3) for d in ds)
            low=sum(d<=2 for d in ds)
            full=ds.count(6)
            slack=316+4*low+2*full-2*s
            assert len(ds)==32 and 4*s+2*full<=632+5*low and slack>=0
            rows.append([i,b,low,full,s,slack])
        costs.append(dict(slack=sum(r[-1] for r in rows),rows=rows))
    return costs

def main(record=False):
    start=time.process_time()
    raw=SOURCE.read_bytes()
    output=[enumerate_faces(graph) for graph in json.loads(raw)['classes']]
    checked=dict(source_sha256=hashlib.sha256(raw).hexdigest(),classes=output)
    if record:
        (ROOT/'charges.json').write_text(json.dumps(dict(checked=checked,cpu_seconds=round(time.process_time()-start,4)),separators=(',',':'))+'\n')
    else:
        assert json.loads((ROOT/'charges.json').read_bytes())['checked']==checked
    print([(i,[a['slack'] for a in row]) for i,row in enumerate(output)])

if __name__=='__main__':
    main('--record' in sys.argv)

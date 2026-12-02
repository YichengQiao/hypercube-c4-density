"""Audit the archived labels directly on the 1,024 edges and 1,792 coordinate squares."""
from collections import defaultdict
from itertools import combinations
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import argparse

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
S=J/'phase61/shore'
def load(p):return [tuple(map(int,row.split())) for row in gzip.decompress(p.read_bytes()).splitlines()]
def key(edge):v,k=divmod(edge,8);return v,v^(1<<k)
def run():
    canonical=runpy.run_path(str(J/'phase57/canonical_key.py'))['key']
    triangles=load(S/'d3.txt.gz')
    residual=load(S/'residual.txt.gz')
    routes=json.loads((S/'coverage.json').read_bytes())['3']['routes']
    squares=defaultdict(set)
    for lo in range(256):
        for i,j in combinations(range(8),2):
            t=1<<i|1<<j
            if lo&t:continue
            for e in (8*lo+i,8*lo+j,8*(lo^(1<<i))+j,8*(lo^(1<<j))+i):
                squares[e].add((lo,t))
    assert len(squares)==1024 and all(len(v)==7 for v in squares.values())
    assert len(set.union(*squares.values()))==1792
    seen=set(); new=[];old=[]
    for idx,word in enumerate(triangles):
        assert len(set(word))==len(word)==15 and all(e in squares for e in word)
        assert [e//8 for e in word if e%8==7]==[0,1,14]
        assert sum(e//8<128 and e%8!=7 for e in word)==4
        syndrome=set()
        for e in word:syndrome^=squares[e]
        assert len(syndrome)==53
        parts=[]
        for i in range(8):
            cross=sum(bool(d & (1<<i)) for _,d in syndrome)
            low=sum(not(lo & (1<<i)) and not(d & (1<<i)) for lo,d in syndrome)
            parts.append((cross,min(low,53-cross-low)))
        assert sum(not(lo&128) and not(d&128) for lo,d in syndrome)==16
        assert sum(bool(lo&128) and not(d&128) for lo,d in syndrome)==28
        assert parts[7]==(9,16) and min(c for c,_ in parts)==9
        oddpairs=set()
        for _,d in syndrome:oddpairs^={d}
        assert len(oddpairs)==7
        k=canonical([key(e) for e in word])[0]
        assert k not in seen;seen.add(k)
        prior={z for c,z in parts if c==9}&{14,20,22}
        if prior:
            assert routes[idx]==['older_split',min(prior)];old.append(idx)
        else:
            assert routes[idx]==['new',509+len(new)]
            assert word==residual[509+len(new)]
            new.append(idx)
    assert len(new)==470 and len(old)==14 and len(seen)==484
    return dict(rows=484,old_rows=old,new_rows=new,
                contiguous_residual_ids=[509,978],
                compressed_parent_sha256=hashlib.sha256((S/'d3.txt.gz').read_bytes()).hexdigest(),
                physical_cubes=[1024,1792],physical_profile=[4,8,3,16,28,9,53])
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('--record',action='store_true')
    args=pa.parse_args();result=run();out=HERE/'catalogue.json'
    if args.record:out.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result==json.loads(out.read_bytes())
    print('484 distinct physical syndromes, 470 charged to new rows, 14 earlier splits:',result['old_rows'])


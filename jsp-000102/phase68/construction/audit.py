"""Read the physical Q8 witnesses without importing any earlier graph checker."""
import argparse
from collections import Counter
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import sys

P = Path(__file__).resolve().parent

def inspect(path):
    rows=[tuple(map(int,z.split())) for z in path.read_text().splitlines()]
    graph=set(rows)
    assert len(rows)==len(graph) and all(0<=x<y<256 and (x^y).bit_count()==1 for x,y in rows)
    degree=[sum((x^y)==1<<d for x,y in rows) for d in range(8)]
    hist=[0]*5
    for pair in itertools.combinations(range(8),2):
        i,j=pair
        for x in range(256):
            if ((x>>i)|(x>>j))&1:continue
            a=x^(1<<i);b=x^(1<<j);z=a^(1<<j)
            hist[sum(t in graph for t in ((x,a),(x,b),(a,z),(b,z)))]+=1
    assert sum(hist)==1792
    return dict(count=len(rows),direction=degree,squares=hist),graph

def compare_gallery():
    stage=P.parents[1]/'phase67/construction'
    sys.path.insert(0,str(stage))
    from search import source_data
    raw,_=source_data()
    corpus=gzip.decompress((stage/'nested-banks.gz').read_bytes())
    def stat(data,n,skip):
        assert len(data)%n==0
        counts=Counter()
        bitmask=int.from_bytes(bytes([1])*128,'little')
        for start in range(0,len(data),n):
            word=int.from_bytes(data[start+skip:start+n],'little')
            nums=[((word>>d)&bitmask).bit_count()//2 for d in range(7)]
            counts[sum(nums),max(nums)]+=1
        assert not any(count and e in (298,299,300) and d>=52 for (e,d),count in counts.items())
        return dict(rows=len(data)//n,sha256=hashlib.sha256(data).hexdigest(),
                    max_at_298=max(d for (e,d) in counts if e==298))
    return [stat(raw,128,0),stat(corpus,130,2)]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--gallery',action='store_true');a=ap.parse_args()
    rec=json.loads(gzip.decompress((P/'controls.json.gz').read_bytes()))['checked']
    clean,g=inspect(P/'new-clean.edges');profile,b=inspect(P/'new-A.edges')
    assert clean==rec['actual'] and profile==rec['A'] and len(g)==671 and len(b)==683 and g <= b
    assert clean['squares'][-1]==0 and profile['squares'][-1]==28
    present={x for x,y in g if x<64 and y==x+64}
    assert set(range(64))-present=={12,21,23,26,27,31,33,34,35,38,41,48}
    print('Q8 clean',clean,'Q8 profile A',profile)
    if a.gallery:
        result=compare_gallery()
        f=P/'gallery.json'
        assert result==json.loads(f.read_bytes());print('Gallery',result)
if __name__=='__main__':main()


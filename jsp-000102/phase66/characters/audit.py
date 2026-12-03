"""Independently expand the rank-two masks and check stars on an actual graph."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import argparse, gzip, hashlib, json, time

D = Path(__file__).resolve().parent
J = D.parents[1]

def physical():
    source = J.parent / 'verification/q8_odd_square_682.json'
    rows = json.loads(source.read_bytes())['edges']
    e = {tuple(sorted(p)) for p in rows}
    assert len(e) == len(rows) == 682
    assert all(0 <= u < v < 256 and (v ^ u).bit_count() == 1 for u,v in e)
    def squares(edges):
        hist = [0]*5
        for i,j in combinations(range(8), 2):
            a,b = 1<<i,1<<j
            for x in range(256):
                if x & (a|b): continue
                hist[sum(p in edges for p in ((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)))]+=1
        return hist
    good, bad = squares(e), squares(e | {(0,8)})
    assert sum(good) == sum(bad) == 1792 and good[4]==0 and bad[4]==5
    holes = {x for x in range(128) if (x, x+128) not in e}
    stars = [[sum(1<<i for i in range(7) if tuple(sorted((x+128*l,(x^(1<<i))+128*l))) in e)
              for x in range(128)] for l in range(2)]
    directional = [sum(1 for u,v in e if v^u == 1<<i) for i in range(8)]
    for a in range(1,128):
        r = a.bit_count()
        for b in (0,1):
            shore = [x for x in range(128) if (a & x).bit_count()%2 == b]
            degrees = [sum((a & layer[x]).bit_count() for layer in stars) for x in shore]
            assert sum(degrees)==sum(directional[i] for i in range(7) if a>>i&1)
            n = len(set(shore) & holes)
            assert sum(d for d,x in zip(degrees,shore) if x not in holes)<=r*(64-n+len(holes)-n)
            for layer in stars:
                assert sum(comb((a & layer[x]).bit_count(),3) for x in shore)<=16*comb(r,3)
    return dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),edges=len(e),vertices=len(set().union(*e)),
                directions=directional,square_histogram=good,append_0_8=bad,character_sides=254)

def census():
    data=json.loads(gzip.decompress((J/'phase64/census/remaining.json.gz').read_bytes()))
    groups=json.loads((J/'phase63/rank2/count.json').read_bytes())['checked']['classes']
    half=[sum(1<<x for x in range(128) if (x&a).bit_count()%2) for a in range(128)]
    masks={}
    dead=[]
    for i,s,m in data:
        if i not in masks:
            fresh=set(range(128)); buckets=[]
            while fresh:
                x=min(fresh);bucket={x^g for g in groups[i]['space']}
                assert len(bucket)==4 and bucket<=fresh
                fresh-=bucket;buckets.append(sum(1<<v for v in bucket))
            masks[i]=buckets
        q=int(s,16) if isinstance(s,str) else s
        word=sum(w for j,w in enumerate(masks[i]) if q&(1<<j))
        assert word.bit_count()==40
        bad=[]
        for a in range(1,128):
            n=(half[a]&word).bit_count()
            l=(5 if a.bit_count()<=5 else 1 if a.bit_count()==6 else 3)
            if min(n,40-n)<l:bad.append(a)
        if bad:
            assert len(bad)==1 and bad[0].bit_count()==6
            dead.append([i,q,m*groups[i]['spaces'],bad[0]])
    source=json.loads((D/'front.json').read_bytes())['checked']
    assert sorted(dead)==sorted([i,q,m,a] for i,q,m,_,_,_,a in source['rows'])
    all_labelled=sum(m*groups[i]['spaces'] for i,_,m in data)
    removed=sum(r[2] for r in dead)
    assert (len(data),len(dead),removed,all_labelled-removed)==(3043,9,967680,446445440)
    return dict(input_classes=len(data),input_labelled=all_labelled,removed=dead,remaining_classes=len(data)-len(dead),
                remaining_labelled=all_labelled-removed)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--receipt',type=Path);a=p.parse_args()
    start=time.process_time(); result=dict(witness=physical(),rank2=census())
    result['cpu_s']=round(time.process_time()-start,4)
    encoded=json.dumps(result,indent=1)+'\n'
    if a.receipt:a.receipt.write_text(encoded)
    print(encoded)

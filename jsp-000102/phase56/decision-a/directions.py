"""Parity audit for defects partitioned by their two physical directions."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json

HERE=Path(__file__).resolve().parent

def audit(n,edges,check=None):
    selected={tuple(sorted(e)) for e in edges}
    profile=[sum((a^b)==1<<i for a,b in selected) for i in range(n)]
    stats=[]
    for i,j in combinations(range(n),2):
        p,q=1<<i,1<<j
        b=0;t=0
        for x in range(1<<n):
            if x&(p|q):continue
            k=sum(edge in selected for edge in ((x,x|p),(x,x|q),(x|p,x|p|q),(x|q,x|p|q)))
            b+=k%2==0;t+=k
        assert t==profile[i]+profile[j]
        assert b%2==((1<<(n-2))-profile[i]-profile[j])%2
        if check:assert b==check[i,j]
        stats.append(b)
    return profile,stats

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');args=ap.parse_args()
    edges=[(x,x|(1<<i)) for i in range(3) for x in range(8) if not x>>i&1]
    for bits in range(1<<12):audit(3,[e for k,e in enumerate(edges) if bits>>k&1])
    source=HERE.parents[2]/'verification/q8_odd_square_682.json'
    old={tuple(e) for e in json.loads(source.read_bytes())['edges']}
    p,b=audit(8,old);assert b==[0]*28
    examples={}
    for sampled in ([(0,8)],[(0,8),(0,4),(13,29)],[(64,192),(10,26),(4,6),(0,2),(93,125)]):
        toggled=set(sampled);graph=old^toggled;g,e=audit(8,graph)
        parity=[sum((a^b)==1<<i for a,b in toggled)%2 for i in range(8)]
        assert len({(g[i]+parity[i])%2 for i in range(8)})==1
        examples[str(len(sampled))]=dict(E=len(graph),D=sum(e),repair_axis_parities=parity)
    A=[88]+[85]*7;pair_odd=[[i,j] for i,j in combinations(range(8),2) if (A[i]+A[j])%2]
    assert pair_odd==[[0,j] for j in range(1,8)]
    data=dict(pair_groups=28,faces_per_group=64,small_graphs=4096,small_pair_counts=12288,
              odd_pair_groups_for_A=pair_odd,possible_repair_parity_vectors=[[1]+[0]*7,[0]+[1]*7],
              original_profile=p,original_all_even_occupancy_counts=b,checks=examples)
    f=HERE/'parity.json'
    if args.record:f.write_text(json.dumps(data,indent=1)+'\n')
    else:assert json.loads(f.read_bytes())==data
    print('checked',12288,'pair parities and three physical repairs')
if __name__=='__main__':main()

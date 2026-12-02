"""Independent physical incidence, support-plane and literal score checks on selected layers."""
import argparse
from collections import Counter
from fractions import Fraction as F
import gzip
import hashlib
from itertools import combinations,permutations,product
import json
from pathlib import Path
import resource
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
def load(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def canonical_q3():
    E=[(x,x^(1<<d)) for x in range(8) for d in range(3) if not x&(1<<d)]
    allmaps=[]
    for order in permutations(range(3)):
        for v in range(8):
            perm=[v^sum(((x>>i)&1)<<order[i] for i in range(3)) for x in range(8)]
            allmaps.append([E.index(tuple(sorted((perm[x],perm[y])))) for x,y in E])
    return [min(sum(1<<dest for j,dest in enumerate(m) if w>>j&1) for m in allmaps) for w in range(4096)]

def cells(adj,k):
    n=len(adj).bit_length()-1
    base3=[(v,i) for v in range(8) for i in range(3) if not v&(1<<i)]
    E=base3 if k==3 else base3+[(v+8,i) for v,i in base3]+[(v,3) for v in range(8)]
    for I in combinations(range(n),k):
        free=sum(1<<i for i in I)
        for x in range(1<<n):
            if x&free:continue
            word=0
            for b,(v,i) in enumerate(E):
                y=x^sum(1<<d for j,d in enumerate(I) if v>>j&1)
                word|=((adj[y]>>I[i])&1)<<b
            yield word,I,x

def literal(masks,pricing):
    source=J.parent/'sources/upper683'
    for filename,label in [('independent_q4.cpp','oracle'),('oracle_linear.txt','linear'),('oracle_matrices.txt','matrix')]:
        assert sha(source/filename)==pricing['source_hashes'][label]
    with tempfile.TemporaryDirectory() as name:
        t=Path(name)
        (t/'driver.cpp').write_text('''#define main authors_oracle_main
#include "independent_q4.cpp"
#undef main
int main(int argc,char**argv) {
  initialize_edges();auto in=readinput(argv[1],argv[2]);auto t=make_scores(in);
  U x;while(std::cin >> x) { if(!q4.legal(x)) return 2;
  std::cout<<"MASK "<<x<<" "<<str(raw_literal_score(x,in,t))<<"\\n"; }
}''')
        subprocess.run(['g++','-std=c++17','-O2','-I',str(source),'driver.cpp','-o','check'],cwd=t,check=True)
        log=subprocess.check_output([t/'check',source/'oracle_matrices.txt',source/'oracle_linear.txt'],
                                    input=''.join(f'{x}\n' for x in sorted(masks)),text=True)
    return {int(w):int(s) for line in log.splitlines() if line.startswith('MASK') for _,w,s in [line.split()]}

def main():
    st=time.monotonic()
    data=load(HERE/'pricing.json')['checked']
    canon=canonical_q3();unavailable=-(1<<59)
    joint={(k,a):row for k,a,*row in data['joint']}; byedge=dict(data['byedge'])
    upper={k:row for k,*row in data['byroot']}
    for (k,a),vals in joint.items():
        assert upper[k][a]==max(vals)
    ex=data['degree_compatible_example']
    interesting={ex['facet'],data['strongest'][0],data['weakest'][0]}
    bank=(J/'phase60/tournament/representatives.txt.gz')
    assert sha(bank)==data['source_hashes']['bank']
    layers={i:bytes.fromhex(line.split()[0].decode()) for i,line in enumerate(gzip.decompress(bank.read_bytes()).splitlines()) if i in interesting}
    sub={i:Counter(w for w,_,_ in cells(a,4)) for i,a in layers.items()}
    init=J.parent/'verification/q8_odd_square_682.json'
    assert sha(init)=='edb710f7fb007d703cf6154966ffd2b615907097433945ebfa8701fa1239e70d'
    g=[0]*256
    for x,y in load(init)['edges']:
        dd=x^y;assert dd.bit_count()==1 and not (g[x]&dd);g[x]|=dd;g[y]|=dd
    control=list(cells(g,4))
    assert len(control)==1120 and sum(k.bit_count() for k,_,_ in control)==35*682
    scores=literal({w for w,I,x in control}|set.union(*(set(cnt) for cnt in sub.values())),data)
    # True colour count in the upper Q3 of each crossing Q4 in a genuine Q8.
    actual,maxima=0,0
    for w,I,x in control:
        if 7 not in I:continue
        root=canon[w&4095];v=(w>>24).bit_count();d=((w>>12)&4095).bit_count()
        val=joint[root,v][d]
        assert scores[w]<=val<=upper[root][v]
        actual+=scores[w];maxima+=val
    assert sum(7 in I for _,I,_ in control)==560
    rmap={r[0]:r for r in data['fixed_layers']}
    for i,a in layers.items():
        _,m,e,S,_,_,_,u,T,_,t,v,new,total=rmap[i]
        assert sum(n*scores[w] for w,n in sub[i].items())==S
        opposite=683-m-e
        top=u*(20*opposite)+280*max(b-u*j for j,b in byedge.items())
        assert top==T
        crossings=t*35*m+v*15*opposite
        for w,I,x in cells(a,3):
            root=canon[w]
            crossings+=max(val-t*b-v*d for b in range(9) for d,val in enumerate(joint[root,b]) if val!=unavailable)
        assert crossings==new and total==new+top+S
    q,z=ex['profiles'];P=list(map(F,data['prices']));r=rmap[ex['facet']]
    price=sum(val*(a+b) for val,a,b in zip(P,q,z))/2
    gap=F(data['base'])-price-F(r[-1],1120*data['den'])
    assert gap==F(ex['margin']) and gap>0
    for xs in [q,z]:
        assert sum(xs)==128 and sum(d*a for d,a in enumerate(xs))==683
    uni=data['uniform_example'];same=uni['both_shores']
    bound=max(v[-1] for v in rmap.values())
    uniform_gap=F(data['base'])-sum(a*v for a,v in zip(same,P))-F(bound,1120*data['den'])
    assert uniform_gap==F(uni['margin']) and uniform_gap>0
    ru=resource.getrusage(resource.RUSAGE_CHILDREN)
    out=dict(checked=dict(layers=sorted(interesting),literal_Q4_masks=len(scores),positive_Q8=682,
                          crossing_witness_faces=560,actual_cross_raw_sum=actual,rooted_cross_upper=maxima,
                          example_margin=str(gap),uniform_margin=str(uniform_gap)),cost=dict(cpu_s=round(time.process_time()+sum(ru[:2]),3),
                          wall_s=round(time.monotonic()-st,3),peak_KiB=max(ru.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)))
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    d=main();file=HERE/'audit.json'
    if args.record:file.write_text(json.dumps(d,indent=2)+'\n')
    else:assert load(file)['checked']==d['checked']
    print(d)


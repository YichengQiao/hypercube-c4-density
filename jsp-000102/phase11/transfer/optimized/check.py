"""Two integer replays of the Gram, edge PSD and COP charges at the new weights."""
from fractions import Fraction as F
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from math import lcm
from pathlib import Path
import argparse
import json
import sys
import time

HERE=Path(__file__).resolve().parent
JSP=HERE.parents[2]
GRAM=JSP/'gram'
sys.path[:0]=[str(HERE.parent),str(GRAM),str(GRAM/'cop')]
import refine
import independent as direct
import verify as grouped
from critical import terms,SOURCE
from gram_features import histogram_rows
from edge_flags import edge_pairs

spec=spec_from_file_location('cop_check',GRAM/'cop/verify.py')
cop=module_from_spec(spec);spec.loader.exec_module(cop)


def scores(w,weight):
    raw=json.loads(w.read_bytes())
    W=lcm(*(q.denominator for q in weight))
    assert all(weight) and sum(weight)==1
    masks,view,flags,sym,dims=direct.lookups()
    terms_list=terms()
    local=cop.vectors(terms_list,raw['cop'],dims)
    assert sha256(SOURCE.read_bytes()).hexdigest()==json.loads((JSP/'rounding/SOURCE_SHA256.json').read_bytes())['cop_terms_general.txt']
    _,base=direct.scores(masks,view,flags,sym,dims,raw,[int(W*v) for v in weight],W)
    # Labelled route, summing a unary COP payoff at each member of all 48 frames.
    marked={}
    for m,(root,v,*_) in flags.items():
        s=local[5][v]
        if root is not None:
            t,i=root;s+=8//sym[t]*local[t][i]
        marked[m]=s*W
    a={}
    for h in masks:
        ims=[p[0][h&15]|p[1][(h>>4)&15]|p[2][h>>8] for p in view]
        rep=min(ims)
        price=base[rep]+sum(marked[m] for m in ims)
        assert rep not in a or a[rep]==price
        a[rep]=price
    # Orbit route independently computes COP neighbourhoods and PSD payoffs.
    grouped.weights=lambda:weight
    b,den=grouped.charge(raw['tangent'])
    assert den==48*W*2**62
    for (rep,row),(h,edge) in zip(histogram_rows(),edge_pairs(),strict=True):
        assert rep==h
        b[h]-=W*sum(count*z[i]*z[j] for (side,i,j),count in edge.items() for z in raw['edge_vectors'][side])
        for (t,ids,mul,adj),choice in zip(terms_list,raw['cop'],strict=True):
            S=set(choice['S']);N={j for i in S for j in adj[i]};v=choice['y']
            assert S.isdisjoint(N) and type(v) is int and v>=0
            plus={ids[i]:mul[i] for i in S};minus={ids[i]:mul[i] for i in N}
            b[h]+=W*sum(c*(2*v*(plus.get(i,0)-minus.get(i,0))-v*v) for i,c in row[t].items())
    assert a==b and len(a)==99 and len(masks)==2902
    return {e:min(v for h,v in a.items() if h.bit_count()==e) for e in range(10)},den


def run(path):
    U,B,t,s,I,_,new=refine.inputs()
    vol=sum(new);assert vol==1-F(444,1048576)
    w=[x/vol for x in new]
    m,den=scores(path,w)
    D=refine.D
    X=(B+t*F(I,32*refine.S))
    Y=D-t*s
    assert X/Y==U and Y>0
    gain_factor=D*vol/Y
    ratio=den/gain_factor
    result,contact,A,L=direct.bound(m,ratio,U)
    assert result==grouped.calibrate(m,ratio,U,12)[0]
    assert all(a>=A+e*L for e,a in m.items())
    assert Y+12*D*vol*L/den>0 and (X-D*vol*A/den)/(Y+12*D*vol*L/den)==result
    prior=F(json.loads((HERE.parent/'transfer.json').read_bytes())['upper'])
    return dict(upper=str(result),decimal=refine.dec(result),author_upper=str(U),improvement_from_author=refine.dec(U-result),
                previous_transfer=str(prior),improvement_from_previous=refine.dec(prior-result),
                original_three_weights=list(map(str,new)),normalized_weights=list(map(str,w)),vol=str(vol),
                denominator=str(den),support=contact,intercept=str(A),slope=str(L),minimum_by_edge_count={e:str(a) for e,a in m.items()},
                witness_sha256=sha256(path.read_bytes()).hexdigest(),source_zip_sha256='d38818acdf55339ec975dd724c90c6fdfec9d15d6ae47f3c0b32935758e58e67',
                checked_orbits=99,checked_labelled_masks=2902,
                conditional_on_author_seven_cube_floor=True,original_floor_replayed_here=False)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('witness',nargs='?',type=Path,default=HERE/'witness.json')
    p.add_argument('--save',action='store_true')
    args=p.parse_args();cpu=time.process_time();wall=time.perf_counter()
    out=run(args.witness)
    out.update(cpu_s=time.process_time()-cpu,wall_s=time.perf_counter()-wall)
    data=json.dumps(out,indent=2)+'\n'
    if args.save:(HERE/'replay.json').write_text(data)
    print(data,end='')

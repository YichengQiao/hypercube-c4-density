"""Reprice Zhou et al.'s integer Q4 query conditional on an actual marked Q7 facet."""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import gzip
import json
from math import lcm
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
OLD=J/'phase9/upper'
AUTHOR=OLD/'.inputs/q8/certificate'
BANK=J/'phase60/tournament/representatives.txt.gz'
sys.path.insert(0,str(OLD))
from profile683 import profiles
def sha(x):return sha256(x).hexdigest()
def get(p):return json.loads(p.read_bytes())

def roles(blob):
    rows=[]
    lower=[[x for x in range(128) if not x>>i&1] for i in range(7)]
    for i,line in enumerate(gzip.decompress(blob).splitlines()):
        s=line.split()[0].decode();a=bytes.fromhex(s)
        deg=[y.bit_count() for y in a]; n=sum(deg)//2
        if not 296<=n<=302:continue
        side=[]
        for j,part in enumerate(lower):
            d=sum(a[x]>>j&1 for x in part); m=(sum(deg[x] for x in part)-d)//2
            side.append(sorted((m,n-m-d)))
        legal=[]
        for h in range(7):
            high=[(v,w) for j,(v,w) in enumerate(side) if j!=h and w>=129]
            low=[(v,w) for j,(v,w) in enumerate(side) if j!=h and w<129]
            if (len(high)==len(low)==3 and 246<=sum(side[h])<=264 and
                all(w<=132 and v<=128 and v+w>=257 for v,w in high) and all(v+w>=253 for v,w in low)):
                legal.append(h)
        if legal:rows.append((i,s,legal))
    assert len(rows)==761 and sum(len(z) for _,_,z in rows)==1820
    return rows

def once(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)

def run():
    src=(J.parent/'sources/upper683/independent_q4.cpp').read_bytes()
    matrix=(AUTHOR/'oracle_matrices.txt').read_bytes(); linear=(AUTHOR/'oracle_linear.txt').read_bytes()
    expected=get(OLD/'q4.json')['criterion']
    assert sha(src)==get(OLD/'facets.json')['source_sha256'] and sha(matrix)==expected['matrix_sha256'] and sha(linear)==expected['linear_sha256']
    text=once(src.decode(),"int main(int argc", '#include <map>\n#include "root.inc"\nint main(int argc')
    text=once(text,' I maximum=', ''' std::array<int,4096> canon{};
 for(int i=0;i<n;++i){int m=legal[i];int least=m;for(auto v:transport[i])least=std::min(least,legal[v]);canon[m]=least;}
 std::vector<Grid> maximum3(4096,Grid(9,missing));Grid maximum4(33,missing);
 std::vector<Rectangle> joint3(4096);for(auto &cc:joint3)for(auto &r:cc) r.fill(missing); I maximum=''')
    text=once(text,'if(z>maximum){maximum=z;', '''int w=__builtin_popcount((unsigned)s);int ne=ec[a]+ec[b]+w;
 auto val=narrow(z); maximum3[canon[a]][w]=std::max(maximum3[canon[a]][w],val);
 maximum3[canon[b]][w]=std::max(maximum3[canon[b]][w],val); maximum4[ne]=std::max(maximum4[ne],val);
 auto &ab=joint3[canon[a]][w][ec[b]], &ba=joint3[canon[b]][w][ec[a]];
 ab=std::max(ab,val);ba=std::max(ba,val);
 if(z>maximum){maximum=z;''')
    text=once(text,'U comparison=3923956094u;', '''inspect_roots(in,t,geom,canon,maximum3,maximum4,joint3);
 for(int d=0;d<=32;++d)if(maximum4[d]!=missing)std::cout<<"BYEDGE "<<d<<" "<<maximum4[d]<<"\\n";
 for(int k:legal)if(k==canon[k]){std::cout<<"BYROOT "<<k;for(auto z:maximum3[k])std::cout<<" "<<z;std::cout<<"\\n";}
 for(int k:legal)if(k==canon[k]) for(int a=0;a<9;++a){std::cout<<"JOINT "<<k<<" "<<a;
 for(auto z:joint3[k][a])std::cout<<" "<<z;std::cout<<"\\n";}
 U comparison=3923956094u;''')
    blob=BANK.read_bytes()
    oldroot=get(J/'phase60/tournament/sieve.json')['checked']
    assert sha(blob)==oldroot['sha256_bank']
    layer=roles(blob)
    rolehash=sha(json.dumps([[i,h] for i,s,h in layer],separators=(',',':')).encode())
    assert rolehash==oldroot['retained_sha256']
    with tempfile.TemporaryDirectory(prefix="q8-marked-price-") as ns:
        t=Path(ns)
        (t/'query.cpp').write_text(text);(t/'root.inc').write_bytes((HERE/'root.inc').read_bytes())
        subprocess.run(['g++','-O3','-std=c++17','query.cpp','-o','query'],cwd=t,check=True)
        data=''.join(f'{i} 85 {s}\n' for i,s,h in layer)
        output=subprocess.check_output([t/'query',str(AUTHOR/'oracle_matrices.txt'),'--linear',str(AUTHOR/'oracle_linear.txt')],input=data,text=True)
    assert 'EXACT_RAW_MAX -37440' in output and 'LEGAL_MARKED_COMPLETIONS 13150453' in output
    tab={k:[list(map(int,l.split()[1:])) for l in output.splitlines() if l.startswith(k+' ')] for k in ['ROOT','BYROOT','BYEDGE','JOINT']}
    assert len(tab['ROOT'])==len(layer) and all(r[0]==i for r,(i,s,h) in zip(tab['ROOT'],layer))
    # The published rounding error and endpoint prices bound every graph; only the Q4 mean is replaced.
    orig=get(OLD/'profiles.json')
    prices=[F(0),*map(F,orig['combined_degree_prices'])]
    base=F(expected['delta'])-F(expected['uniform_error'])
    den=(F(expected['oracle_raw_maximum'])/F(expected['query_max']))
    assert den.denominator==1 and base-F(-37440,int(den))==F(orig['threshold'])
    P=list(profiles(683))
    coeffs=lcm(*(z.denominator for z in prices))
    vals=[sum(int(y*coeffs)*n for y,n in zip(prices,row)) for row in P]
    # Compare with the previously certified joint (two shores) profile list,
    # including Q5 star cuts and leaf injection from phase 9.
    sys.path.insert(0,str(OLD/'.deps'))
    import numpy as np
    from math import comb
    facets=get(OLD/'facets.json')['maxima']
    H=np.array([row[1:5] for row in facets],dtype=np.int64);Z=np.array([row[5] for row in facets],dtype=np.int64)
    hyp=np.array([[sum(n[d]*comb(d,j)*comb(8-d,4-j) for d in range(9)) for j in range(1,5)] for n in P],dtype=np.int64)
    rest=[-(-(F(s,coeffs)*560*den).numerator//(F(s,coeffs)*560*den).denominator) for s in vals]
    constraint=2*560*base*den
    limit=-(-constraint.numerator//constraint.denominator)
    alive=np.ones((len(P),len(P)),dtype=bool)
    for v in get(OLD/'planes.json'):
        intercept=int(np.max(Z-H@v))
        row=np.array(rest,dtype=np.int64)+560*intercept+hyp@v
        alive&=row[:,None]+row[None,:]>=limit
    leaf=np.array([p[1] for p in P]);full=np.array([p[8] for p in P])
    alive&=(leaf[:,None]<=full[None,:])&(leaf[None,:]<=full[:,None])
    star=np.array([[sum(p[d]*comb(d,j) for d in range(9))*comb(8-j,5-j) for j in range(1,6)] for p in P])
    for *v,b in get(OLD/'star-planes.json'):
        q=star@v;alive&=(q[:,None]+q[None,:]<=448*b)
    assert int(alive.sum())==239830
    ii,jj=np.nonzero(alive)
    pairscore=sorted(vals[i]+vals[j] for i,j in zip(ii,jj))
    from bisect import bisect_left
    effect=[];coupled=[];example_physical=None
    pa=np.array(P,dtype=np.int32)
    score_vec=np.array(vals,dtype=np.int64) if max(map(abs,vals))<2**62 else None
    assert score_vec is not None and 2*max(map(abs,vals))<2**63
    all_scores=score_vec[ii]+score_vec[jj]
    symmetric_indexes=[(int(i),int(q)) for q,(i,j) in enumerate(zip(ii,jj)) if i==j]
    eligible_for_all=np.ones(len(ii),dtype=bool)
    eliminated_for_all=np.ones(len(ii),dtype=bool)
    def ranges(degs):
        lo=np.zeros(len(P),dtype=np.int32);small=lo.copy();ok=lo==0
        for d in range(8):
            lo=np.maximum(0,degs[d]+lo-pa[:,d]);ok&=lo<=degs[d];small+=lo
        ok&=lo<=pa[:,8]
        hi=np.minimum(degs[7],pa[:,8]);large=hi.copy()
        for d in reversed(range(7)):
            hi=np.minimum(degs[d],pa[:,d+1]-degs[d+1]+hi);large+=hi
        assert (small[ok]<=large[ok]).all()
        return small,large,ok
    for r,(idx,s,hs) in zip(tab['ROOT'],layer):
        assert r[0]==idx
        threshold=2*coeffs*(base-F(r[-1],1120*int(den)))
        integercut=-(-threshold.numerator//threshold.denominator)
        affected=bisect_left(pairscore,integercut)
        effect.append([r[0],affected])
        a=bytes.fromhex(s)
        local=[Counter(a[x].bit_count() for x in range(128) if x.bit_count()%2==k) for k in range(2)]
        (lo,hi,ok),(lo1,hi1,ok1)=map(ranges,local)
        compatible=ok[ii]&ok1[jj]&(lo[ii]+lo1[jj]<=85)&(hi[ii]+hi1[jj]>=85)
        eligible_for_all&=compatible
        eliminated_for_all&=all_scores<integercut
        surviving=compatible&(all_scores>=integercut)
        coupled.append([idx,int(compatible.sum()),int(surviving.sum())])
        if example_physical is None and (compatible&~surviving).any():
            x=int(np.flatnonzero(compatible&~surviving)[0]);i,j=ii[x],jj[x]
            a85=max(int(lo[i]),85-int(hi1[j]))
            assert a85<=min(int(hi[i]),85-int(lo1[j]))
            slack=base-(F(vals[i]+vals[j],2*coeffs)+F(r[-1],1120*int(den)))
            example_physical=dict(facet=idx,light_normal=85,possible_heavy=hs,profiles=[P[i],P[j]],
                                  vertical_counts=[a85,85-a85],margin=str(slack))
    worst=min(tab['ROOT'],key=lambda r:r[-1]);best=max(tab['ROOT'],key=lambda r:r[-1])
    symmetric=[i for i,q in symmetric_indexes if eligible_for_all[q] and eliminated_for_all[q]]
    symmetric.sort(key=lambda i:(sum(P[i][:5])+sum(P[i][7:]),-sum(n*(d in (4,7)) for d,n in enumerate(P[i])),P[i]))
    uniform_example=None
    if symmetric:
        i=symmetric[0]
        uniform_example=dict(both_shores=P[i],bottleneck_facet=best[0],
                             margin=str(base-(F(vals[i],coeffs)+F(best[-1],1120*int(den)))))
    k=worst[0]
    example=next(([P[i],P[j]] for i,j in zip(ii,jj) if F(vals[i]+vals[j],2*coeffs)+F(worst[-1],1120*int(den))<base),None)
    return dict(den=int(den),base=str(base),prices=[str(z) for z in prices],author_Q4_max=-37440,raw_completions=13150453,
                root_orbits=len(tab['BYROOT']),byroot=tab['BYROOT'],byedge=tab['BYEDGE'],joint=tab['JOINT'],fixed_layers=tab['ROOT'],
                ordered_profiles_before=239830,extra_exclusions=effect,after_facet_degrees=coupled,
                example=example,degree_compatible_example=example_physical,
                profiles_uniformly_degree_compatible_but_ruled_out=int((eligible_for_all&eliminated_for_all).sum()),
                same_profile_count=len(symmetric),uniform_example=uniform_example,
                strongest=worst,weakest=best,source_hashes=dict(oracle=sha(src),matrix=sha(matrix),linear=sha(linear),bank=sha(blob)))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');cfg=ap.parse_args()
    st=time.monotonic()
    ans=json.loads(json.dumps(run()))
    ru=resource.getrusage(resource.RUSAGE_CHILDREN)
    costs=dict(cpu_s=round(time.process_time()+sum(ru[:2]),3),wall_s=round(time.monotonic()-st,3),
               max_rss_KiB=max(ru.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    f=HERE/'pricing.json'
    if cfg.record:f.write_text(json.dumps(dict(checked=ans,cost=costs),separators=(',',':'))+'\n')
    else:assert get(f)['checked']==ans
    e=ans['extra_exclusions']
    print('layers',len(e),'new per layer',min(n for _,n in e),max(n for _,n in e),'strongest',ans['strongest'],'weakest',ans['weakest'],'example',ans['example'],costs)


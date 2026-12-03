"""Exact dual certificate for the two directions on which all three full roots agree."""
import argparse,hashlib,json,time
from itertools import combinations,permutations,product
from math import comb
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT={0,15,51}
EVEN=[x for x in range(256) if x.bit_count()%2==0]
def symmetry():
    out=[]
    for r0,r1,r2 in permutations(ROOT):
        left=[((15>>k)&1,(51>>k)&1) for k in range(8)]
        right=[(((r1^r0)>>k)&1,((r2^r0)>>k)&1) for k in range(8)]
        kinds=sorted(set(left))
        for choices in product(*(permutations(i for i,h in enumerate(right) if h==k) for k in kinds)):
            pi=[None]*8
            for k,places in zip(kinds,choices):
                for i,j in zip((i for i,v in enumerate(left) if v==k),places,strict=True):pi[i]=j
            image=[sum(((x>>i)&1)<<j for i,j in enumerate(pi)) for x in range(256)]
            assert {image[r]^r0 for r in ROOT}==ROOT
            out.append((r0,image))
    assert len(out)==96
    return out
def expand(divisor):
    data=json.loads((HERE/'cmp-0-0.json').read_bytes())
    assert data['roots']==[0,15,51] and not any(data[k] for k in ['mark','median','badcap','heavy'])
    group=symmetry();deg=[0]*9;separate=[];credit=0
    for label,w in data['prices']:
        kind,D,*rest=label
        if kind==0:continue
        w=round(w/divisor)
        if not w:continue
        if kind==9:deg[D]=w;continue
        if kind==14:
            assert D==192 and w<0;credit=-w;continue
        assert kind in (2,3,6) and D.bit_count()==kind
        base,*plane=rest
        for S,B in sorted({(p[D],(p[base]^t)&~p[D]) for t,p in group}):
            separate.append([S,B,*plane,-w])
    return {'roots':sorted(ROOT),'axes':[6,7],'degree':deg,'credit':credit,'terms':sorted(separate)}
def prove(cert):
    assert set(cert)=={'roots','axes','degree','credit','terms'} and cert['roots']==sorted(ROOT) and cert['axes']==[6,7]
    tau=cert['credit'];assert isinstance(tau,int) and tau>0
    d=cert['degree'];assert len(d)==9 and all(isinstance(x,int) for x in d)
    faceCost=0;onVertex={v:[] for v in EVEN};planeTypes={}
    for f in cert['terms']:
        S,B,*rest,w=f;K=S.bit_count()
        assert all(isinstance(x,int) for x in f) and w>0 and 0<=S<256 and 0<=B<256 and B&S==0
        cells=[v for v in EVEN if v&~S==B];assert len(cells)==2**(K-1)
        if K in (2,3):
            assert not rest
            ub=1;charge=[int(j==K) for j in range(K+1)]
        else:
            assert K==6 and len(rest)==3
            a,b,c=rest;known=sum(r in cells for r in ROOT)
            # One shore has exactly one global degree-four point, so local low count v<=1.
            # Enumerate the full one-sided integer relaxation using both congruence and the published bound.
            ub=max(a*s+b*q+c*v for v in (0,1) for q in range(known,33) for s in range(160)
                   if 4*s+2*q<=632+5*v and (s+v-32-q)%3==0)
            planeTypes[a,b,c,known]=ub
            charge=[a*comb(j,3)+b*int(j==6)+c*int(j<=2) for j in range(7)]
        faceCost+=w*ub
        for v in cells:onVertex[v].append((S,[w*u for u in charge]))
    maxima=[];domain=0
    for x in EVEN:
        best=None
        for m in range(256):
            k=m.bit_count()
            if (x in ROOT and m!=255) or (x not in ROOT and k not in (4,5,6)):continue
            if any((x^r).bit_count()==2 and m&(x^r)==(x^r) for r in ROOT):continue
            domain+=1
            val=d[k]+tau*((m>>6)&3).bit_count()-sum(weights[(S&m).bit_count()] for S,weights in onVertex[x])
            best=val if best is None else max(best,val)
        assert best is not None
        maxima.append(best)
    fixed=d[4]+89*d[5]+35*d[6]+3*d[8]
    num=sum(maxima)+faceCost-fixed
    return dict(maximum_common=num//tau,numerator=num,denominator=tau,gap_at_170=170*tau-num,
                face_cost=faceCost,fixed_degree_price=fixed,star_upper=sum(maxima),physical_states=domain,
                prices=len(cert['terms']),histogram=sorted([str(k),v] for k,v in planeTypes.items()),site_maxima=maxima)
def main(record):
    file=HERE/'common-certificate.json'
    if record:
        candidates=[]
        for den in [1,4,10,20,30,40,50,75,100,125,140,156,175,190,205,210,215,216,216.8,216.9,217,217.5,218,220,221,225,230,240,250]:
            cert=expand(den);v=prove(cert)
            if v['maximum_common']<170:candidates.append((cert['credit'],sum(abs(x) for x in cert['degree']),cert))
        assert candidates
        cert=min(candidates,key=lambda t:t[:2])[2]
        file.write_text(json.dumps(cert,separators=(',',':'))+'\n')
    t=time.process_time();val=prove(json.loads(file.read_bytes()));dt=round(time.process_time()-t,4)
    assert val['maximum_common']<=169
    f=HERE/'common-checked.json'
    checked=dict(checked=val,sha256=hashlib.sha256(file.read_bytes()).hexdigest(),cpu_s=dt)
    if record:f.write_text(json.dumps(checked,indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==val and json.loads(f.read_bytes())['sha256']==checked['sha256']
    print({k:v for k,v in val.items() if k not in ('histogram','site_maxima')},dt)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');main(ap.parse_args().record)

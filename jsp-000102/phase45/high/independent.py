"""Second physical score using endpoint-restriction and the phase-15 Python form tables."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import resource
import sys
import time
from zipfile import ZipFile
H=Path(__file__).resolve().parent
J=H.parents[1]
sys.path.insert(0,str(J/'phase15/tangents'))
from check_physical import audit, cubic, luts, np, pair_gram, physical_edges, read
from price_flags import minorant

def traces():
    global_edges=[(x,x^(1<<i)) for i in range(7) for x in range(128) if not x&(1<<i)]
    index={p:i for i,p in enumerate(global_edges)}
    assert len(index)==448
    projections=[]
    # Complement every local coordinate and run varying directions in reverse order.
    for fixed in combinations(range(7),3):
        varying=sorted(set(range(7))-set(fixed),reverse=True)
        for vertex in range(128):
            if any(vertex & (1<<i) for i in varying):continue
            run=[vertex|sum(1<<j for pos,j in enumerate(varying) if not (v>>pos)&1) for v in range(16)]
            projections.append([index[tuple(sorted((run[a],run[b])))] for a,b in physical_edges()])
    assert len({tuple(v) for v in projections})==280
    squares=[]
    for i,j in combinations(range(7),2):
        for x in range(128):
            a=x^(1<<i);b=x^(1<<j);c=a^(1<<j)
            if min(x,a,b,c)==x:
                squares.append(sum(1<<index[tuple(sorted(e))] for e in ((x,a),(x,b),(a,c),(b,c))))
    assert len(set(squares))==672
    return projections,squares

def score4(words):
    m=np.array(words,dtype=np.uint32)
    cost=np.zeros(len(m),dtype=object)
    orbit_price,_=audit.orbit_prices(J/'phase12/faceprice/lp-witness.json')
    prices={word:fee for (_,orbit),fee in zip(audit.cube_orbits(),orbit_price,strict=True) for word in orbit}
    assert len(prices)==2902
    price_lut=np.array([prices.get(i,0) for i in range(4096)],dtype=object)
    e4=physical_edges(); e3=[(x,x^(1<<j)) for j in range(3) for x in range(8) if not x&(1<<j)]
    assert e3==audit.check.direct.edges(3)
    for axis in range(4):
        for side in (0,1):
            vertices=[x for x in range(16) if (x>>axis)&1==side]
            ids=[e4.index((vertices[a],vertices[b])) for a,b in e3]
            codes=sum(((m>>s)&1)<<j for j,s in enumerate(ids))
            assert all(int(i) in prices for i in np.unique(codes))
            cost+=price_lut[codes]
    edgefees,vertexfees=luts(flexible=True)
    for ids in cubic.oriented_codes(m):cost-=np.array(edgefees,dtype=object)[ids]
    for ids in pair_gram.square_pairs(m):cost-=np.array(vertexfees,dtype=object)[ids]
    fees=read(J/'phase15/tangents/flex-degree.json')
    for x in range(16):
        star=np.uint32(sum(1<<i for i,e in enumerate(e4) if x in e))
        cost-=np.array(fees,dtype=object)[np.bitwise_count(m&star)]
    a,s,*_=minorant(read(J/'phase15/tangents/flex-profiles.json'),fees)
    value=5*cost-5*int(a)-s.numerator*np.bitwise_count(m).astype(object)
    assert a.denominator==1 and s.denominator==5 and min(value)>=0
    return dict(zip(words,map(int,value),strict=True))

def run():
    projections,squares=traces()
    with ZipFile(J/'phase11/latest/.cache/asymptotic-certificate.zip') as z:
        archive=json.loads(z.read('transfer.json'))
    K=Fraction(read(J/'phase19/stability/final.json')['K']);B=int(archive['floor_used'])
    ff={}
    for label,score in archive['scores'].items():
        if int(score)<=B:continue
        mask=int(label,16);assert all(mask & f != f for f in squares)
        ff[label]=Counter(sum(((mask>>j)&1)<<b for b,j in enumerate(f)) for f in projections)
    costs=score4(sorted({v for row in ff.values() for v in row}))
    cutoff=80000000000000*(1<<40);records=read(H/'catalog.json');rows=[]
    assert len(records)==len(ff)==192
    for label,ex,a,c in records:
        recovery=sum(m*max(0,costs[v]-cutoff) for v,m in ff[label].items())*K/1400
        assert [ex,a,c]==[int(archive['scores'][label])-B,str(Fraction(archive['penalties'][label])),str(recovery)]
        rows.append((ex,Fraction(a),recovery))
    out=read(H/'transfer.json')['checked'];t=Fraction(out['old_slope'])
    rho=max(ex/(t*a+c) for ex,a,c in rows)
    assert rho==Fraction(out['rho'])
    d=Fraction(out['old_denominator']);D=1680*2**46
    u=(B*(1-rho)+rho*d*Fraction(out['previous']))/(D*(1-rho)+rho*d)
    assert u==Fraction(out['cap_only'])
    bare=read(J/'phase11/transfer/optimized/replay.json')
    v=Fraction(bare['vol'])/Fraction(bare['denominator'])
    intercept=(1-rho)*(B-D*v*int(bare['intercept']))+rho*d*Fraction(out['previous'])
    slope=(1-rho)*(D+D*v*int(bare['slope'])*12)+rho*d
    assert slope>0
    u=intercept/slope
    assert u==Fraction(out['upper'])
    return dict(high=192,square_tests=len(ff)*len(squares),four_faces=len(ff)*len(projections),
                distinct_relabelled_words=len(costs),rho=str(rho),upper=str(u))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    c=time.process_time();w=time.monotonic();result=run()
    cost=dict(cpu_s=round(time.process_time()-c,3),wall_s=round(time.monotonic()-w,3),peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if args.record:(H/'independent.json').write_text(json.dumps(dict(checked=result,cost=cost),indent=1)+'\n')
    else:assert read(H/'independent.json')['checked']==result
    print(result['high'],result['four_faces'],cost)

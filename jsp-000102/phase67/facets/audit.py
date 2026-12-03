"""Independent integer and physical audit of the eleven-hole bound, without an LP."""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import resource
import time

HERE=Path(__file__).resolve().parent
def coordinates():
    full=[]
    for parity in (0,1):
        sites=[x for x in range(64) if x.bit_count()%2==parity]
        compat={x:{y for y in sites if (x^y).bit_count()>=4} for x in sites}
        counts=[0]*6;tetra=[]
        def choose(todo,clique):
            counts[len(clique)]+=1
            if len(clique)==4:tetra.append(tuple(clique))
            assert len(clique)<5
            for j,x in enumerate(todo):
                choose([v for v in todo[j+1:] if v in compat[x]],clique+[x])
        choose(sites,[])
        tests=0
        for chosen in tetra:
            for y in sites:
                if y in chosen:continue
                # Of the six physical directions exactly one is absent.
                for missing in range(6):
                    decoy=63^(1<<missing)
                    assert any((y^x).bit_count()==2 and (decoy&(y^x))==y^x for x in chosen)
                    tests+=1
        full.append(dict(parity=parity,distance_cliques=counts,physical_five_masks_tested=tests))
    return full

def cube_three():
    vertices=range(8);edge=[(a,b) for a,b in combinations(vertices,2) if (a^b).bit_count()==1]
    incident=[sum(1<<i for i,e in enumerate(edge) if x in e) for x in vertices]
    faces=[]
    for four in combinations(vertices,4):
        mask=sum(1<<k for k,(x,y) in enumerate(edge) if x in four and y in four)
        if mask.bit_count()==4:faces.append(mask)
    assert len(faces)==6
    hist=Counter()
    for bits in range(1<<len(edge)):
        if any(bits&f==f for f in faces):continue
        sh=[sum(bits&incident[x]==incident[x] for x in vertices if x.bit_count()%2==t) for t in (0,1)]
        assert max(sh)<=1
        hist[sum(sh)]+=1
    stars=set();cubes=0
    for a,b in combinations(range(6),2):
        for u in range(64):
            if u&(1<<a|1<<b):continue
            cubes+=1
            for x in (u,u^(1<<a),u^(1<<b),u^(1<<a)^(1<<b)):
                for y in (x,x+64):
                    key=(y,a,b);assert key not in stars;stars.add(key)
    assert cubes==240 and len(stars)==128*comb(6,2)
    return dict(c4free_3cube_hist=dict(sorted(hist.items())),vertical_3cubes=cubes,potential_rooted_triples=len(stars),upper=cubes*max(hist))

def price_data():
    # Add five times the number of sites to Zhou's one-sided Q6 inequality.
    weight=[4*comb(d,3)+2*(d==6)-5*(d<=2)+5 for d in range(7)]
    def residual(d,hole):
        return 156*hole+174+2*weight[d]+20*comb(d,2)*(1-hole)-84*d
    costs=[[residual(d,k) for d in range(7)] for k in (0,1)]
    assert weight==[0,0,0,9,21,45,87]
    assert costs==[[174,90,26,0,0,44,144],[330,246,162,96,36,0,0]]
    edgefloor=2*(6*85-2*132);pricecap=4*632+128*5;paircap=480
    bounds=[156*2*h+174*128+2*pricecap+20*paircap-84*edgefloor for h in range(12)]
    assert max(bounds[:10])<0 and bounds[10]==0
    # Under equality each hole site has degree 5 or 6; every other site has degree 3 or 4.
    exact=[]
    for z6 in range(21):
        for o4 in range(109):
            z5=20-z6;o3=108-o4
            degrees=z5*5+z6*6+o3*3+o4*4
            pairs_o=o3*3+o4*6
            p=z5*weight[5]+z6*weight[6]+o3*weight[3]+o4*weight[4]
            if (degrees,pairs_o,p)==(edgefloor,paircap,pricecap):exact.append([z5,z6,o3,o4])
    assert exact==[[4,16,56,52]]
    four_shores=[v for v in product(range(5),repeat=4) if sum(v)==exact[0][1]]
    assert four_shores==[(4,4,4,4)]
    assert all(sum(32-x for x in v if x<4)<exact[0][0] for v in four_shores)
    extra={f: min(h for h in range(65) if 7*f<=6*h+2040) for f in (302,303,304)}
    assert list(extra.values())==[13,14,15]
    return dict(prices_by_degree=weight,nonhole_slack=costs[0],hole_slack=costs[1],degree_lower=edgefloor,
                price_upper=pricecap,rooted_triples_upper=paircap,slack_upper_at_h_0_to_11=bounds,
                equality_z5_z6_o3_o4=exact,general_integer_bound='7E <= 13h + 1592',conditional_minimum_h_at_facet_size=extra)

def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');a=p.parse_args();start=time.process_time()
    ck=dict(q6=coordinates(),q3=cube_three(),algebra=price_data())
    obj=json.loads(json.dumps(ck));fd=HERE/'audit.json';elapsed=time.process_time()-start
    if a.record:fd.write_text(json.dumps(dict(checked=obj,cpu_s=round(elapsed,5),peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
    else:assert json.loads(fd.read_bytes())['checked']==obj
    print(ck,round(elapsed,4),'CPU seconds')
if __name__=='__main__':main()

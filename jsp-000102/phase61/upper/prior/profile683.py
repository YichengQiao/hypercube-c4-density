"""Extend the published affine parity price to all admissible 683-edge profiles."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import comb
import json
from pathlib import Path
import time

HERE=Path(__file__).resolve().parent
Q8=HERE/".inputs/q8"
def read(p):return json.loads(p.read_bytes())

def coefficients(archive,values):
    # All valid profiles have sum 128, so even a constant term is representable.
    basis={}
    for p,y in zip(archive,values,strict=True):
        row=list(map(F,[*p["degrees"][1:],y]))
        for j,q in sorted(basis.items()):
            if row[j]:row=[x-row[j]*w for x,w in zip(row,q)]
        k=next((j for j in range(8) if row[j]),None)
        if k is None:
            assert row[-1]==0
            continue
        basis[k]=[x/row[k] for x in row]
    assert set(basis)==set(range(8))
    coeff=[F(0)]*8
    for k in reversed(range(8)):coeff[k]=basis[k][-1]-sum(a*b for a,b in zip(basis[k][k+1:8],coeff[k+1:]))
    assert all(sum(a*b for a,b in zip(p["degrees"][1:],coeff))==v for p,v in zip(archive,values))
    return [F(0),*coeff]

def profiles(m):
    c=[735,534,333,177,66,0,0,105,345]
    b=[40,30,20,11,4,0,0,5,16]
    budget=138432-201*m
    ds=[1,2,3,4,7,8]
    for counts in product(*(range(budget//c[d]+1) for d in ds)):
        x=[0]*9
        for d,z in zip(ds,counts):x[d]=z
        x[5]=6*(128-sum(x))-m+sum(d*z for d,z in enumerate(x))
        x[6]=128-sum(x)
        if min(x)>=0 and sum(a*z for a,z in zip(c,x))<=budget and sum(a*z for a,z in zip(b,x))<=6912-10*m:
            yield tuple(x)

def main():
    ap=ArgumentParser()
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    start=time.process_time()
    data=Q8/"instances/pricing"
    cert=read(Q8/"certificate/EXACT_COMBINATION.json")
    D=int(cert["common_denominator"])
    A=read(data/"PROFILE_SNAPSHOT.json")["remaining"]
    assert {tuple(p["degrees"]) for p in A}=={p for m in range(684,689) for p in profiles(m)}
    coeff=coefficients(A,cert["alpha_numerators"])
    # Rebuild the same eight coefficients from actual equality and inequality
    # rows, without fitting profile values. Constants use sum n_d = 128.
    y=[F(x,cert["multiplier_denominator"]) for x in cert["y"]]
    entries=read(data/"B684_ACTIVE_83_PARAMETERS.json")["rows"]
    direct=[F(0)]
    for d in range(1,9):
        price=y[1]/128
        for j in range(5):price-=y[2+j]*comb(d,j)*comb(8-d,4-j)/8960
        price-=(y[71+d]*(8-d)+y[80+d]*d)/512
        for entry in entries:
            row=entry["full_metadata_row"]
            w=F(entry["positive_weight"])
            if row["kind"].startswith("CONDITIONAL_VERTEX"):
                scale=row["positive_power2_normalization"]
                price+=w*10**6*(784-2*(28-comb(8-d,2))**2)/(128*784*scale)
            if row["kind"]=="GLOBAL_MAXIMAL_LEAF":price+=w*((d==8)-(d==1))
            if row["kind"]=="RETAINED_NEIGHBOR_DEGREE_CAPACITY" and row["degree"]==d:
                price+=w*(8*d-comb(d,2))/(512*16)
        direct.append(price)
    assert direct==[x/D for x in coeff],(direct,[x/D for x in coeff])
    beta=cert["beta_numerators"]
    raw=read(data/"GENERATOR_HISTOGRAMS.json")
    groups=read(data/"GENERATOR_DEDUPLICATION.json")["groups"]
    endpoint={}
    for value,group in zip(beta,groups,strict=True):
        for j in group:
            h=raw[j];r=h["root_retained"];counts=h["counts"]
            endpoints=tuple(r+sum(x for i,x in enumerate(counts) if i&flag) for flag in (1,2))
            for d in endpoints:
                key=(r,d)
                endpoint[key]=max(endpoint.get(key,value),value)
    c=[(1024*coeff[d]+(8-d)*endpoint.get((0,d),0)+d*endpoint.get((1,d),0))/(1024*D) for d in range(9)]
    assert all((int(d<8) == int((0,d) in endpoint) or d==0) for d in range(1,9))
    assert all((1,d) in endpoint for d in range(1,9))
    G=read(Q8/"certificate/RESULT.json")
    q4den=read(Q8/"certificate/LOCAL_PRICE_SCORE.json")["integer_score_positive_denominator"]
    threshold=F(G["delta_exact"])-F(-37440,q4den)-F(G["uniform_error_exact"])
    overall=list(profiles(683))
    vals=[sum(z*a for z,a in zip(x,c)) for x in overall]
    # Feasible profile pairs require the average of their two upper scores to
    # reach the threshold. Other geometric conditions may further restrict them.
    from bisect import bisect_left
    order=sorted(vals)
    bad=sum(bisect_left(order,2*threshold-x) for x in order)
    perm=[i for i,x in enumerate(vals) if x+max(vals)>=2*threshold]
    result={"profiles":len(vals),"ordered_pairs":len(vals)**2,"excluded_ordered_pairs":bad,
            "excluded_single_sides":len(vals)-len(perm),"surviving_single_sides":len(perm),
            "alpha_coefficients":[str(x/D) for x in coeff[1:]],"combined_degree_prices":[str(x) for x in c[1:]],
            "threshold":str(threshold),"best_price":str(max(vals)),"worst_price":str(min(vals)),
            "best_profile":overall[vals.index(max(vals))],"archive_profiles_checked":len(A),
            "child_free_cpu_s":time.process_time()-start}
    out=json.dumps(result,indent=2)
    if args.out:args.out.write_text(out+"\n")
    print(out)

if __name__=="__main__":main()

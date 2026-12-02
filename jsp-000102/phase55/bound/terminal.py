"""Reserve the high-free guarantee before sharing high-facet surplus."""
from fractions import Fraction as F
import json, sys, time
from floor import HERE, J, floor, read
sys.path.insert(0,str(J/"phase48/high"))
from pricing import inputs

def terminal(A=None, data_inputs=None, b=None):
    base=floor(A,b)
    A,G=F(base["A"]),F(base["G"])
    inc=2*(524802648499736-A)
    near=4770109643063136
    b=F(base["b"])
    weights={q:F(x) for q,x in read("phase48/high/witness.json")["weights"].items()}
    joint=read("phase53/price/joint.json")
    opposite=read("phase54/opposite/opposite.json")["checked"]
    prices={}
    for row,top in zip(joint,opposite,strict=True):
        h=row["word"]
        assert h==top["word"]
        D={v["lateral_at_least"]:84-v["eligible"] for v in row["frontier"]}
        [one]=top["frontier"]
        assert one["lateral_at_least"]==1
        raw=[(inc*m,1+s,f"ordinary-{s}") for s,m in D.items()]
        raw.extend(((inc*D[0],2,"high-0"),(inc*(84-one["eligible"]),3,"high-1"),
                    (inc*max(57,D[0])+2*(near-14*A)+7*b/8,1,"near")))
        prices[h]=raw
    assert all(2*(F(y)-14*A)>=b*int(e)/64 for e,y in base["ordinary"].items())
    assert 2*(583326475086960-524802648499736)>=b/64
    G=min(G,A+min(amount for raw in prices.values() for amount,occ,label in raw)/224)
    reserve=224*(G-A)
    fees,cases={},{}
    for h,raw in prices.items():
        fee,label=min(((amount-reserve)/(14*occ),label) for amount,occ,label in raw)
        assert fee>=0
        fees[h]=fee
        cases[h]=label
    data,_,_,numbers=inputs() if data_inputs is None else data_inputs
    tau,K,d,N,d0,I0=numbers
    L=F(2**40,600)
    scores=[]
    for h,excess,a,info,boards in data:
        for mask in boards:
            assert all(raw>=2**39*A for q,raw,_ in info)
            adj=K*sum((raw-2**39*A)*(2*weights[q]-bool(mask&(1<<i))*weights[q]**2)
                      for i,(q,raw,_) in enumerate(info))/4200
            den=tau*a+adj+K*L*fees[h]
            assert den>0
            scores.append((excess/den,h,mask))
    for h,x,a,_ in read("phase45/high/catalog.json"):
        if h not in fees:scores.append((F(x)/(tau*F(a)),h,-1))
    rho=max(r for r,h,mask in scores)
    den=(1-rho)*d0+rho*d
    assert den>0 and 0<rho<=1
    U=((1-rho)*I0+rho*(N-K*L*G))/den
    improvement=F(read("phase54/bound/terminal.json")["checked"]["upper"])-U
    assert improvement>0
    return dict(upper=str(U),upward18=-(-U.numerator*10**18//U.denominator),
                rho=str(rho),G=str(G),A=str(A),b=str(b),gain_vs_54=str(improvement),
                extra_per_high_seven={k:str(v) for k,v in fees.items()},limiting=cases,
                attaining=[[h,m] for r,h,m in scores if r==rho])

if __name__=="__main__":
    start=time.process_time()
    facts=terminal()
    p=HERE/"terminal.json"
    if "--record" in sys.argv:p.write_text(json.dumps({"checked":facts},indent=2)+"\n")
    else:assert read(p)["checked"]==facts
    print(facts["upward18"],float(F(facts["gain_vs_54"])),round(time.process_time()-start,3))

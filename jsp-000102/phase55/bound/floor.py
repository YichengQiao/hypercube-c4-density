"""Price the eight-cubes containing no high seven-dimensional facet."""
from fractions import Fraction as F
from pathlib import Path
import json, sys
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
def read(p):
    return json.loads((J/p).read_bytes())

def floor(A=None,b=None):
    old=read("phase48/high/transfer.json")["checked"]
    witness=read("phase55/bound/witness.json")
    A=F(witness["A"]) if A is None else F(A)
    cat=read("phase55/window/catalogue.json")["checked"]
    assert cat["new_five_edge_counts"]==[40]
    S,M,N=524802648499736,583326475086960,4770109643063136
    small,low128,low100=28743977400,17249640394576,222864942475072
    b=F(witness["b"]) if b is None else F(b)
    assert b>=0
    table=read("phase19/geometry/final.json")["checked"]["by_case"]
    sizes=read("phase19/transfer/many-5.json")["checked"]["true_minima"]
    assert cat["cutoff"]+2==M and 0<=A<S
    thin=read("phase55/bound/reprice.json")["checked"]
    ordinary,intact={},{}
    for e,cap in enumerate((8,3,2,0,0)):
        improvements={
            "two 128,128":2*low128+12*M,
            "three 100":3*low100+11*M,
            "two 12,100":small+low100+12*M,
            "two 100,128":low100+low128+12*M,
            "one":min(low100+(13-e)*S+e*M, small+S+12*M)}
        def fee(name,values):
            lower=max(values[e],improvements.get(name,0))
            return 6*(-(-lower//6))
        intact[e]=min(fee(name,values) for name,values in table.items() if len(values)>e)
        opts=[intact[e]]
        if cap:
            opts.append(cap*A+e*M+(14-e-cap)*S)
            opts.extend((low100+A+e*M+(12-e)*S, small+A+12*M))
        if e==0:
            for d,graphs in thin.items():
                opts.append((14-int(d))*A+min(cost for word,cost in graphs))
        ordinary[e]=min(opts)
    for e in (5,8):
        ordinary[e]=min(r[3] for r in sizes if r[0]==e and not r[2])
    assert min(r[3] for r in sizes if r[2])==N
    dp=[{0:F(0)}]
    for _ in range(16):
        nxt={}
        for n,x in dp[-1].items():
            for e,y in ordinary.items():
                if n+e not in nxt or x+y<nxt[n+e]:nxt[n+e]=x+y
        dp.append(nxt)
    records=[]
    for k,T,Y in old["local_bounds"]:
        for e,sumordinary in dp[16-k].items():
            if (e+8*k)%2:continue
            V=(e+8*k)//2
            if V<8*k-T:continue
            max_eligible=0 if k>=3 else (5 if k==2 else 64)
            carried=F(Y)-2*max_eligible*max(0,F(old["A"])-A)
            z=max(carried,N*k+sumordinary)+b*(k-T-F(V,64))
            records.append((z,k,T,V))
    least=min(row[0] for row in records)
    assert least>0
    return {"A":str(A),"b":str(b),"G":str(least/224),"base_raise":str(least/224-A),
            "intact":{str(e):str(x) for e,x in intact.items()},
            "ordinary":{str(e):str(x) for e,x in ordinary.items()},
            "rows":len(records),"attaining":[row[1:] for row in records if row[0]==least]}
if __name__=="__main__":
    data=json.loads(json.dumps(floor()))
    f=HERE/"floor.json"
    if "--record" in sys.argv:f.write_text(json.dumps({"checked":data},indent=2)+"\n")
    else:assert data==json.loads(f.read_bytes())["checked"]
    print(data)

"""Independent physical signed-deviation evaluation of both sets of 28 dual certificates."""
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time
from verify import HERE,check,compose,decode,packing

def main():
    begin=time.process_time()
    c=json.loads((HERE/"search.json").read_bytes())["checked"]["best"]["0-0"]
    a,b=decode(c["left"]),decode(c["right"]);g=compose(a,b,packing(a&b,7)[0])
    signature=hashlib.sha256("".join(f"{x} {y}\n" for x,y in sorted(g)).encode()).hexdigest()
    assert signature=="971ef59ed01404e435c44c0b47cf110f7ba0742dbcac94f9538b1c20615fa0b9"
    assert check(g,8)["squares"]==[0,295,12,1485,0]
    axes=[1<<d for d in range(8)]
    spans=[f for f in range(256) if 2<=f.bit_count()<=7]
    # The physical code of each edge is 8*lower_endpoint+axis.
    faces=[(f,z) for f in spans for z in range(256) if (f&z)==0]
    bounds={2:3,3:9,4:24,5:56,6:132};stats={}
    width=10**6
    for name,keep in [("six-prices.json.gz",False),("keep-prices.json.gz",True)]:
        data=json.loads(gzip.decompress((HERE/name).read_bytes()))
        assert len({tuple(r["closed"]) for r in data})==28
        nums=[];ncoeff=0;dims=set();max_slack=0
        for row in data:
            u,v=row["closed"];assert 0<=u<v<8
            charge={};total=682*width;seen=set()
            for r,m in row["price"]:
                assert r not in seen and 0< m and 0<=r<len(faces);seen.add(r);ncoeff+=1
                span,base=faces[r];d=span.bit_count();dims.add(d)
                es=[]
                for i,bit in enumerate(axes):
                    if not bit&span:continue
                    free=span^bit;y=free
                    while True:
                        x=base|y;es.append((x,x|bit));q=8*x+i
                        charge[q]=charge.get(q,0)+m
                        if not y:break
                        y=(y-1)&free
                assert len(es)==d*(1<<(d-1)) and len(set(es))==len(es)
                slack=bounds[d]-sum(e in g for e in es)
                assert slack>=0
                if keep:assert slack==0
                total+=m*slack;max_slack=max(max_slack,slack)
            for x in range(256):
                for i,bit in enumerate(axes):
                    if x&bit:continue
                    edge=(x,x|bit);present=edge in g;delta=width-charge.get(8*x+i,0)
                    if i in (u,v) and (present or not keep):continue
                    total+=max(0,-delta if present else delta)
            assert total==row["numerator"] and total//width==682
            nums.append(total)
        stats[name]=dict(boards=len(nums),positive_weights=ncoeff,used_dimensions=sorted(dims),
                         minimum=min(nums),maximum=max(nums),largest_charged_slack=max_slack)
    path=HERE/"dual-audit.json"
    if "--record" in sys.argv:path.write_text(json.dumps(dict(checked=stats,cpu_seconds=round(time.process_time()-begin,4)),indent=1)+"\n")
    else:assert json.loads(path.read_bytes())["checked"]==stats
    print(stats)
if __name__=="__main__":main()

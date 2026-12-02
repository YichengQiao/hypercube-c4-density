"""Map the known one-square, 683-edge physical graph to one of the 65 charts."""
from itertools import permutations, combinations
import json
from pathlib import Path
from model import base, shared, predicate, PAIRS, model

HERE=Path(__file__).resolve().parent
def main():
    original=[tuple(map(int,r.split())) for r in (HERE.parents[1]/"phase57/layers/one-square.edges").read_bytes().splitlines()]
    h=next(i for i in range(8) if sum((x^y)==1<<i for x,y in original)==88)
    light=sorted(set(range(8))-{h})
    def initial(x):
        return ((x>>h)&1)+sum(((x>>i)&1)<<(k+1) for k,i in enumerate(light))
    selected={tuple(sorted((initial(x),initial(y)))) for x,y in original}
    es,_,faces=base["cube"](8)
    ids={e:i for i,e in enumerate(es,1)}
    _,_,cells=shared();present={ids[e] for e in selected}
    at={}
    for x in range(128):
        at[x]=[k for k,(a,b) in enumerate(PAIRS) if len(present.intersection(cells[k,x>>a&1,x>>b&1]))>=129]
    x=max(at,key=lambda v:len(at[v]))
    pairs=at[x][:7]
    assert len(pairs)==7
    allowed=[r["mask"] for r in json.loads((HERE/"branches.json").read_bytes())["seven_faces"]]
    for perm in permutations(range(7)):
        mask=sum(1<<PAIRS.index(tuple(sorted((perm[PAIRS[k][0]],perm[PAIRS[k][1]])))) for k in pairs)
        if mask in allowed:break
    else:raise ValueError("No chart")
    def iso(v):
        y=v^(x<<1)
        return (y&1)+sum(((y>>(i+1))&1)<<(perm[i]+1) for i in range(7))
    new={ids[tuple(sorted((iso(v),iso(w))))] for v,w in selected}
    n,cls=model("seven_faces",allowed.index(mask))
    original_count=base["compact"](8,[88]+[85]*7)
    _,base_cls,_,bg=original_count
    def extend(gates):
        for ins,carry,out in gates:
            s=sum(j in new for j in ins)
            if (s>=2 if carry else s%2):new.add(out)
    extend(bg)
    more=base["Counter"](original_count[0])
    for k in range(21):
        if (mask>>k)&1:more.add(cells[k,0,0])
    extend(more.gates)
    fail=[j for j,c in enumerate(cls) if not any((abs(l) in new)==(l>0) for l in c)]
    assert len(fail)==1 and fail[0]<len(faces)==1792
    print("mapped heavy axis",h,"to zero; chart",allowed.index(mask),"added constraints violated",0,
          "failed physical square",fail[0],"variables",n)
if __name__=="__main__":main()


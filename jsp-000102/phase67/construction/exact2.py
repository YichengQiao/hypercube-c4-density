"""Exact arbitrary two-column replacements on each of six deposited Q8 witnesses."""
import json
from itertools import combinations
from pathlib import Path
import sys
import time
from verify import compose,decode,packing,check

HERE=Path(__file__).resolve().parent
def insert(x,d,b):
    return (x&((1<<d)-1))|((x>>d)<<(d+1))|(b<<d)

def pricing(original,i,j):
    # position[t][x] embeds internal vertex x in (bit j,bit i)=divmod(t,2).
    position=[[insert(insert(x,i,t&1),j,t>>1) for x in range(64)] for t in range(4)]
    all_edges=[(x,x^(1<<d)) for x in range(64) for d in range(6) if not x>>d&1]
    quads=[{(x,y) for x,y in all_edges if (v[x],v[y]) in original} for v in position]
    fixed={e for e in original if (e[0]^e[1]) not in (1<<i,1<<j)}
    channels=[(0,1),(2,3),(0,2),(1,3)]
    conflicts=[quads[a]&quads[b] for a,b in channels]
    optimum=len(original); best=original;nodes=0;first=None;first_overlap=None
    cache={}
    def maximum(r,ban):
        if (r,ban) not in cache:
            edges={e for e in conflicts[r] if not((ban>>e[0]|ban>>e[1])&1)}
            allowed,match=packing(edges,6)
            allowed={x for x in allowed if not ban>>x&1}
            assert len(allowed)+len(match)==64-ban.bit_count()
            cache[r,ban]=allowed
        return cache[r,ban]
    def visit(bans):
        nonlocal optimum,best,nodes,first,first_overlap
        nodes+=1
        choices=[maximum(r,b) for r,b in enumerate(bans)]
        upper=len(fixed)+sum(map(len,choices));shared=set.intersection(*choices)
        if first is None:first=upper;first_overlap=sorted(shared)
        if upper<=optimum:return
        if upper-len(shared)>optimum:
            use=choices[:-1]+[choices[-1]-shared]
            candidate=fixed|{(position[a][x],position[b][x]) for (a,b),S in zip(channels,use) for x in S}
            assert check(candidate,8)["squares"][4]==0
            best=candidate;optimum=len(best)
        if optimum==upper:return
        x=min(shared)
        for r in range(4):
            child=bans.copy();child[r]|=1<<x
            visit(child)
    visit([0]*4)
    assert len(best)==optimum and check(best,8)["squares"][4]==0
    return dict(axes=[i,j],upper_at_root=first,first_overlap=first_overlap,optimum=optimum,nodes=nodes,
                add=sorted(map(list,best-original)),drop=sorted(map(list,original-best)))

def main():
    start=time.process_time();data=json.loads((HERE/"search.json").read_bytes())["checked"]["best"];output={}
    for key,c in sorted(data.items()):
        a,b=decode(c["left"]),decode(c["right"]);g=compose(a,b,packing(a&b,7)[0])
        output[key]=[pricing(g,i,j) for i,j in combinations(range(8),2)]
    fn=HERE/"two-columns.json"
    if "--record" in sys.argv:fn.write_text(json.dumps(dict(checked=output,cpu_seconds=round(time.process_time()-start,4)),indent=1)+"\n")
    else:assert output==json.loads(fn.read_bytes())["checked"]
    from collections import Counter
    print({k:dict(Counter(r["optimum"] for r in v)) for k,v in output.items()})
if __name__=="__main__":main()

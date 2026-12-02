"""An explicit four-edit mask passing every single-quartet test in its coherent chart."""
from pathlib import Path
import json
from verify_dual import HERE,physical,vertices,triples,tcol,tariff,rank
TRIPLES=(11,14,21,22,25,35,37,38,56,67,69,76,82,104,112)
EXCEPTIONS=(0,1,2,4)

def main():
    down={x for x in vertices if rank(x)<=2}|set(TRIPLES)
    m=down-set(EXCEPTIONS)
    assert len(m)==40 and all((x&~(1<<k)) in down for x in down for k in range(7))
    closure=set(m)
    for j in range(7):closure|={x&~(1<<j) for x in closure}
    assert closure==down
    rows,bounds=physical((),EXCEPTIONS)
    active=[x for x in vertices if rank(x)<=3]
    vec=[int(x in TRIPLES) for x in triples]+[int(x in EXCEPTIONS) for x in active]
    from itertools import combinations
    minimum=2**20
    for i,j in combinations(range(7),2):
        caps=[]
        for ab in range(4):
            cell={x for x in vertices if 2*(x>>i&1)+(x>>j&1)==ab}
            holes=m&cell;u=len(holes)
            internal=sum((x|(1<<k)) in holes for x in holes for k in range(7) if not x>>k&1)
            caps.append(min(132,144-u,112+4*u-internal,
                        112+sum(4-rank(x)+rank(ab) for x in down&cell)+len(cell&set(EXCEPTIONS))))
        minimum=min(minimum,sum(caps))
        surplus=sum(caps)-513;assert surplus>=0
        for idx in range(4):
            cut=min(caps[idx],surplus);caps[idx]-=cut;surplus-=cut
        vec.extend(caps)
    assert all(l<=x<=h for x,(l,h) in zip(vec,bounds))
    stop=next(i for i,(row,_) in enumerate(rows) if any(k>=len(vec) for k in row))
    assert all(sum(v*vec[k] for k,v in row.items())<=b for row,b in rows[:stop])
    chart=next(i for i,c in enumerate(json.loads((HERE/"dual.json").read_bytes()))
               if c["exceptions"]==list(EXCEPTIONS) and not c["fours"])
    extended=[k for k,w in json.loads((HERE/"dual.json").read_bytes())[chart]["terms"] if k>=stop]
    assert extended
    print({"holes":len(m),"closure":len(closure),"unlinked_rows_satisfied":stop,
           "minimum_pair_capacity":minimum,"shared_slot_chart":chart,"active_shared_rows":len(extended)})
if __name__=="__main__":main()

"""Record shore coverage and check a sample of the tiny radius-zero models."""
from collections import Counter
from model import groups,model,Solver
from pathlib import Path
import json
def read(F):
    blocks=groups(F)
    sides=Counter()
    for b in blocks:
        for (_,spare),m,_,_,_,_ in b:
            others=sum(x>=128 for x,y in m)
            sides[str(others)]+=1
    found=[]
    for i in range(0,len(blocks),max(1,len(blocks)//20)):
        c,n=model(blocks[i],0)
        with Solver(name='g4',bootstrap_with=c) as s:
            if s.solve():
                m=set(s.get_model())
                assert all(any(l in m for l in row)for row in c)
                found.append(i)
    assert found
    return dict(F=F,boards_by_other_shore_deletions=dict(sides),relaxed_sat=found)
if __name__=='__main__':
    if not __debug__:raise ValueError
    out=list(map(read,(2,3,4)))
    p=Path(__file__).with_name('controls.json')
    if p.exists():assert json.loads(p.read_text())==out
    print(json.dumps(out))

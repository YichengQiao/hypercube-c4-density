"""Expand all spatial symmetries and compare with a direct labelled enumeration."""
from itertools import permutations,combinations,product
import time,json
from pathlib import Path
from roles import forms,scalars
def geometry(F):
    ed={(x,y)for x,y in combinations(range(256),2)if x//128==y//128 and (x^y).bit_count()==1}
    assert len(ed)==896
    # Lateral squares through (0,1) on the first F transverse axes.
    sq=[{(x,y) for x,y in ed if x in [0,1,1<<j,1+2**j]and y in [0,1,1<<j,1+2**j]}-{(0,1)} for j in range(1,F+1)]
    world=ed-{(0,1)}-set.union(*sq)
    raw=set()
    for picked in product(*sq):
        for rest in combinations(world,4-F):
            a=picked+rest
            if F==2 and len(set(sum(a,())))==len(set(sum(picked,())))+4: continue
            raw.add(tuple(sorted(a)))
    if F==2:
        for i in [0,1]:
            for u in sq[i]:raw.add(tuple(sorted(sq[1-i]|{u})))
    seed=list(forms(F));seen=set()
    for l,r,s in product(permutations(range(1,1+F)),permutations(range(1+F,7)),(0,1)):
        axes=(0,)+l+r+(7,)
        m=[s^sum(1<<p for j,p in enumerate(axes)if x>>j&1)for x in range(256)]
        act={edge:tuple(sorted(m[i]for i in edge))for edge in ed}
        for _,cols,_ in seed:seen.add(tuple(sorted(act[e]for e in cols)))
    assert seen==raw
    return dict(F=F,representatives=len(seed),labelled=len(raw),scalar_count=len(list(scalars(F))))
def identities():
    assert not list(scalars(0)) and not list(scalars(1))
    for d in range(1,9):
        charge=4*(d<=1)+3*(d<=2)+2*(d<=3)+(d<=4)+(d>=7)+2*(d>=8)
        assert charge==(d-5)*(d-6)//2
        for a in (0,1):
            x=0
            for i in range(1,8):
                r,h=(a,d>i)if i>=4 else(1-a,d<=i)
                x+=int(r and h)+int(not((1-r)and h))
            assert x==7+(2*a-1)*(d-4)
            assert (6-d if a else d-5)>=-charge
    for f in (2,3,4):
        assert all(q+y+f-12<=2 and p<=4 for q,p,y,u in scalars(f))
    assert all(q+y==10 and y<=1 for q,p,y,u in scalars(2))
if __name__=='__main__':
    if not __debug__:raise ValueError
    identities()
    result=list(map(geometry,(2,3,4)))
    path=Path(__file__).with_name('geometry.json')
    if path.exists():assert json.loads(path.read_text())==result
    print(json.dumps(result))

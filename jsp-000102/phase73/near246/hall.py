"""Small independent test of the exact pinned transfer criterion."""
from pathlib import Path
from itertools import product
from time import process_time
import json,sys
def subsets(v):
    s=v
    while s:
        yield s
        s=(s-1)&v
    yield 0
def check():
    total=good=pinned=0
    choices=[1<<u|1<<v for u,v in product(range(3),range(3,6))]
    for sel in range(512):
        E=[e for k,e in enumerate(choices)if sel>>k&1]
        covers=[k for k in range(64)if all(e&k for e in E)]
        for m in covers:
            if m.bit_count()!=3:continue
            nb=[]
            for r in subsets(m):
                n=0
                for e in E:
                    if e&r:n|=e&~m
                nb.append((r,n.bit_count()))
            for t in subsets(m):
                ans=not any(k.bit_count()<3 and (t&~k).bit_count()<=3-k.bit_count() for k in covers)
                hall=all(d>=(r&~t).bit_count()+int(bool(r&t)) for r,d in nb)
                assert ans==hall
                total+=1;good+=hall
                pinned+=hall and min(u.bit_count()for u in covers)<3
    return dict(tested=total,no_transfer=good,need_pins=pinned)
if __name__=='__main__':
    start=process_time();checked=check();print(checked)
    d=Path(__file__).with_suffix('.json')
    if '--record'in sys.argv:d.write_text(json.dumps(dict(checked=checked,cpu_s=process_time()-start))+'\n')
    else:assert checked==json.loads(d.read_text())['checked']

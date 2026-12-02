"""Identify the actual six-roots which can be discounted next to a low-cost seven-face."""
from itertools import combinations
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
sys.path.insert(0,str(J/'phase47/high'))
from importlib.util import module_from_spec,spec_from_file_location
sp=spec_from_file_location('old_five_trace',J/'phase47/high/trace.py')
trace=module_from_spec(sp);sp.loader.exec_module(trace)
def read(p):return json.loads(p.read_bytes())
def facts():
    near=read(J/'phase17/four/window.json')['checked']['classes']
    high=read(J/'phase46/high/overlap.json')['checked']['patterns']
    pro=trace.projections(7,5);keys=[];masks=[];orbit={}
    for axes in combinations(range(7),5):
        f=[j for j in range(7) if j not in axes]
        keys.extend(tuple(2*j+(x>>j&1) for j in f) for x in range(128) if all(not x>>i&1 for i in axes))
    for case in near:
        pool=set();v=int(case['representative'],16);uu=[trace.cut(v,p) for p in pro]
        for u in uu:
            if u not in orbit:
                img=trace.orbit(u);orbit.update({z:img for z in img})
            pool.update(orbit[u])
        assert {u.bit_count() for u in uu}=={48,52,56}
        masks.append(pool)
    result=[]
    for h,_ in high:
        g=int(h,16);traces=[trace.cut(g,p) for p in pro]
        hit=[tuple(i for i,z in enumerate(traces) if z in pool) for pool in masks]
        # Any physical Q5 lying in a root lies in its physical recipient, with those two fixed positions.
        protected={q for group in hit for i in group for q in keys[i]}
        result.append((h,tuple(sorted(protected)),[len(x) for x in hit]))
    return result
if __name__=='__main__':print([(h[-6:],p,c) for h,p,c in facts()])


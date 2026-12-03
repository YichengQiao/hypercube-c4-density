"""Count-preserving physical positive/negative controls on each distinct hole mask in the 83-board test."""
from itertools import combinations
import argparse,collections,json
from solve import AXES,D,E,IX,cpu,formula,inputs
from pysat.solvers import Solver

def direct(mask,words):
    raw=set()
    for l,word in enumerate(words):
        for i,(u,v) in enumerate(E):
            if word>>i&1:raw.add((u+64*l,v+64*l))
    raw.update((x,x+64) for x in range(64) if not mask>>x&1)
    # Independent test: common neighbours of a pair of vertices in the full graph.
    a=[set() for _ in range(128)]
    for x,y in raw:a[x].add(y);a[y].add(x)
    count=sum(len(a[x]&a[y])*(len(a[x]&a[y])-1)//2 for x in range(128) for y in range(x))//2
    deg=[sum((x^y)==1<<i for x,y in raw) for i in range(7)]
    return count,deg

def test(h):
    words=[0,0]
    for j,(x,y) in enumerate(E):words[x.bit_count()%2]|=1<<j
    n4,profile=direct(h,words);assert n4==0 and profile==[32]*6+[53]
    # Force two common edges in the two layers while conserving the column sum.
    t=next(i for i,(x,y) in enumerate(E) if not ((h>>x)|(h>>y))&1 and words[0]>>i&1)
    s=next(i for i in range(32*(t//32),32*(t//32+1)) if words[1]>>i&1)
    invalid=[words[0],(words[1]^(1<<s))|(1<<t)]
    bad,p=direct(h,invalid);assert p==profile and bad>=1
    n,cs=formula(h,profile[:6]);assume=lambda ws:[(192*l+i+1)*(1 if ws[l]>>i&1 else -1) for l in range(2) for i in range(192)]
    with Solver(name='cadical195',bootstrap_with=cs) as sol:
        assert sol.solve(assumptions=assume(words)) and not sol.solve(assumptions=assume(invalid))
    return [str(h),t,s,bad]
def main(record):
    st=cpu();homes=sorted({int(r['holes']) for r in inputs()});rows=[test(h) for h in homes]
    path=D/'controls.json';ck=dict(masks=len(homes),positive='192 horizontal, 53 vertical',negative='same seven directional counts',results=rows)
    if record:path.write_text(json.dumps(dict(checked=ck,cpu_s=round(cpu()-st,4)),separators=(',',':'))+'\n')
    else:assert json.loads(path.read_bytes())['checked']==ck
    print('tested',len(rows),'physical square-free and count-preserving corrupted pairs',round(cpu()-st,4),'CPU seconds')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');main(p.parse_args().record)

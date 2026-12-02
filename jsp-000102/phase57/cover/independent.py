"""Independently enumerate all switch assignments on every listed physical board."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import json,time
from generate import IDS, LEDGER, HERE
import gzip

def run():
    nodes=range(256)
    def code(x,y):
        a=min(x,y);bit=(x^y).bit_length()-1
        return a*8+bit
    # A face is recovered from its two opposite vertices, then its sparse sides are sorted.
    faces=set()
    for x,y in combinations(nodes,2):
        d=x^y
        if d.bit_count()!=2:continue
        ds=[1<<k for k in range(8) if d>>k&1]
        a,b=x^ds[0],x^ds[1]
        faces.add(tuple(sorted((code(x,a),code(x,b),code(y,a),code(y,b)))))
    assert len(faces)==1792
    sides=sorted(faces); rows=gzip.decompress(LEDGER.read_bytes()).splitlines()
    results=[]
    for row in IDS:
        w=list(map(int,rows[row].split()))
        selected=[tuple(i for i,e in enumerate(w) if e in F) for F in sides]
        assert Counter(map(len,selected))=={0:1713,1:53,2:26}
        mark={s[0] for s in selected if len(s)==1}
        all_marks=sum(1<<i for i in mark)
        ne=[0]*15
        for s in selected:
            if len(s)==2:
                a,b=s; ne[a]|=1<<b;ne[b]|=1<<a
        assert sum(x.bit_count() for x in ne)==52
        # Gray-code walk. Update the cut only along the edges incident to the flipped switch.
        old=0;cut=0;best=-100;above=0;cost=Counter()
        for t in range(32768):
            new=t^(t>>1)
            if t:
                bit=new^old;k=bit.bit_length()-1;inc=ne[k]
                opposite=(inc & (old^32767 if old&bit else old)).bit_count()
                cut+=inc.bit_count()-2*opposite
            r=new.bit_count();k=(new&all_marks).bit_count()
            best=max(best,cut+2*k-3*r)
            if cut>3*r:
                above+=1;cost[k]+=1
                assert k<=4
            old=new
        assert best==10
        odd_dirs=sum(sum(e%8==i for e in w)%2 for i in range(8))
        assert odd_dirs in (1,7)
        results.append(dict(row=row,max_charge=best,roles_above_3r=above,roles_by_cover_size=dict(sorted(cost.items())),odd_directions=odd_dirs))
    row=371;w=set(map(int,rows[row].split()));edges={e for s in sides for e in s}
    ref={e for e in edges if (e//8&((1<<(e%8))-1)).bit_count()%2}
    defect={s for s in sides if len(w.intersection(s))%2}
    assert len(defect)==53
    rng=Random(57)
    for trial in range(20000):
        spin=rng.getrandbits(256)
        def state(e):
            v,i=divmod(e,8)
            return ((spin>>v)^(spin>>(v^(1<<i)))^(e in ref)^(e in w))&1
        if any(all(state(e) for e in s) for s in defect):continue
        G={e for e in edges if state(e)}
        histogram=Counter(len(G.intersection(s)) for s in sides)
        assert not histogram[4] and {s for s in sides if len(G.intersection(s))%2==0}==defect
        e=next(e for s in sides if len(G.intersection(s))==3 for e in s if e not in G)
        bad=G|{e}
        bad_squares=sum(set(s)<=bad for s in sides)
        assert bad_squares>0
        ctrl={'trial':trial,'graph_edges':sorted(G),'occupancy':[histogram[k] for k in range(5)],
              'mutation':e,'mutated_full':bad_squares,'seed':57,'spin':hex(spin)}
        break
    else:raise AssertionError('positive control')
    return {'rows':results,'raw_roles':32768*len(results),'control':ctrl}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');arg=ap.parse_args()
    t=time.process_time();res=run();f=HERE/'independent.json'
    if arg.write:f.write_text(json.dumps(res,separators=(',',':'))+'\n',encoding='utf-8')
    assert json.loads(f.read_text(encoding='utf-8'))==json.loads(json.dumps(res))
    c=res['control'];print(len(res['rows']),res['raw_roles'],len(c['graph_edges']),c['occupancy'],c['mutation'],c['mutated_full'],round(time.process_time()-t,3))


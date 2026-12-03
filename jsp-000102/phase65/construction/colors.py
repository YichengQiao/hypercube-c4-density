"""Exact two-shore coloring of the ten surviving occupancy maps; no solver."""
from board import D, ED, SQUARES, source, glue, describe
from itertools import product
from collections import Counter
import hashlib, json, sys

def analyze(P,removed):
    olda,oldb,role=source()
    for e in P:assert role[e]==0;role[e]=1
    for e in removed:assert role[e]==2;role[e]=1
    common={ED[i] for i in range(448) if role[i]==2}
    single={i for i in range(448) if role[i]==1}; qlist=[]
    for q in SQUARES:
        if all(role[i] for i in q):
            qlist.append(tuple(i for i in q if role[i]==1))
    adj={i:[] for i in single}
    for qq in qlist:
        assert len(qq)>=2
        if len(qq)==2:
            u,v=qq;adj[u].append(v);adj[v].append(u)
    component={};bit={};groups=[];contradiction=False
    for i in sorted(single):
        if i in component:continue
        group=[];groups.append(group);todo=[i];component[i]=len(groups)-1;bit[i]=0
        while todo:
            u=todo.pop();group.append(u)
            for v in adj[u]:
                if v in component:
                    if bit[u]==bit[v]:contradiction=True
                    continue
                bit[v]=bit[u]^1;component[v]=component[u];todo.append(v)
    _,nu=glue(common,common);accepted=[]
    if not contradiction:
        assert len(groups)<20
        # Fix the first component's orientation. The omitted simultaneous
        # reversal exchanges the two physical shores and is always distinct.
        for rest in product((0,1),repeat=len(groups)-1):
            choice=(0,)+rest
            low={e for e in single if bit[e]^choice[component[e]]}
            if not all(0<len(set(q)&low)<len(q) for q in qlist):continue
            a=common|{ED[e] for e in low};b=common|{ED[e] for e in single-low}
            assert describe(a,7)['squares'][4]==describe(b,7)['squares'][4]==0
            accepted.append(dict(lower=len(a),upper=len(b),original=({frozenset(a),frozenset(b)}=={frozenset(olda),frozenset(oldb)})))
    return dict(promoted=P,demoted=removed,matching=nu,pair_component_sizes=sorted(map(len,groups)),
                pair_odd_cycle=contradiction,colorings_modulo_shore_swap=accepted)

def calculate():
    rows=[]
    for s in (D/'occupancy.txt').read_text().splitlines():
        if not s.startswith('W '):continue
        a,b=s.split('/');prefix=list(map(int,a.split()[1:]));k,h,*prom=prefix;rem=list(map(int,b.split()))
        assert h==1 and len(prom)==len(rem)==k
        rows.append(analyze(prom,rem))
    assert len(rows)==10 and all(k['matching']>=44 for k in rows)
    return rows

if __name__=='__main__':
    rows=calculate();path=D/'colorings.json'
    if '--record' in sys.argv:path.write_text(json.dumps(rows,indent=2)+'\n')
    else:assert rows==json.loads(path.read_text())
    print([(len(r['promoted']),r['matching'],r['pair_odd_cycle'],len(r['colorings_modulo_shore_swap'])) for r in rows])

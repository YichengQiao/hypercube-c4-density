"""Render the independently checkable orientation tables and one bad face per rejected orientation."""
from board import *
import json, sys

def rendered():
    oa,ob,initial=source()
    rows=json.loads((D/'colorings.json').read_text())
    def mask(edges):return sum(1<<(7*x+(x^y).bit_length()-1) for x,y in edges)
    tables=[];witnesses=[]
    for row in rows:
        r=initial.copy()
        for e in row['promoted']+row['demoted']:r[e]=1
        single={e for e in range(448) if r[e]==1};common={ED[e] for e in range(448) if r[e]==2}
        adj={e:[] for e in single}
        for q in SQUARES:
            if sorted(r[e] for e in q)==[1,1,2,2]:
                u,v=[e for e in q if r[e]==1];adj[u].append(v);adj[v].append(u)
        groups=[];seen=set()
        for root in sorted(single):
            if root in seen:continue
            group=[set(),set()];pending=[(root,0)]
            while pending:
                e,s=pending.pop()
                if e in seen:assert ED[e] in group[s];continue
                seen.add(e);group[s].add(ED[e]);pending.extend((f,s^1) for f in adj[e])
            groups.append(group)
        tables.append('#['+', '.join(f'({hex(mask(v0))}, {hex(mask(v1))})' for v0,v1 in groups)+']')
        cases=[]
        for c in range(1<<len(groups)):
            a=common.copy();b=common.copy()
            for j,g in enumerate(groups):a.update(g[c>>j&1]);b.update(g[1-(c>>j&1)])
            if {frozenset(a),frozenset(b)}=={frozenset(oa),frozenset(ob)}:cases.append(0);continue
            q=next([ED[e] for e in square] for square in SQUARES if all(ED[e] in a for e in square) or all(ED[e] in b for e in square))
            x=min(v for e in q for v in e);d,j=sorted({(v^w).bit_length()-1 for v,w in q})
            cases.append(49*x+7*j+d)
        witnesses.append('#'+str(cases))
    return ('def sourceLower : Nat := '+hex(mask(oa))+'\n'+'def sourceUpper : Nat := '+hex(mask(ob))+'\n'+
            'def parts : Array (Array (Nat × Nat)) := #[\n'+',\n'.join(tables)+']\n'+
            'def witnesses : Array (Array Nat) := #[\n'+',\n'.join(witnesses)+']\n')

if __name__=='__main__':
    path=D/'Matching65.lean';s=path.read_text(encoding='utf-8')
    begin='-- BEGIN COLOR DATA\n';end='-- END COLOR DATA'
    a,b=s.split(begin);_,c=b.split(end);doc=a+begin+rendered()+end+c
    if '--write' in sys.argv:path.write_text(doc,encoding='utf-8')
    else:assert doc==s

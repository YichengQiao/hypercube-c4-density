"""Reconstruct the source, ten intersections, and shared matching in Lean's sparse physical numbering."""
from board import *
import json, sys

def data():
    rows=json.loads((D/'colorings.json').read_text());a,b,_=source()
    def sparse(e):x,y=e;return 7*x+(x^y).bit_length()-1
    maps=[(a&b)-{ED[e] for e in row['demoted']} for row in rows]
    common=set.intersection(*maps)
    adj={x:[] for x in range(128) if x.bit_count()%2==0}
    for x,y in sorted(common):
        if y in adj:x,y=y,x
        adj[x].append(y)
    mate={}
    def augment(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in mate or augment(mate[y],seen):
                mate[y]=x;return True
        return False
    for x in adj:augment(x,set())
    edges=sorted(tuple(sorted((x,y))) for y,x in mate.items())
    assert len(edges)==44 and len(set(sum((list(e) for e in edges),[])))==88
    rest=[x for x in range(128) if all(x not in e for e in edges)]
    # Each board uses its own physical double mask, not a common overestimate.
    sparse_edges=[(x,(x^y).bit_length()-1) for x,y in edges]
    common_words=[sum(1<<sparse(e) for e in m) for m in maps]
    root=read('source.edges');vertical=sum(1<<x for x in range(128) if (x,x+128) in root)
    return ('def matchEdges : List (Nat × Nat) := '+str(sparse_edges)+'\n'+
           'def rest : List Nat := '+str(rest)+'\n'+
           'def charts : Array Nat := #['+',\n'.join(map(hex,common_words))+']\n'+
           'def sourceCross : Nat := '+hex(vertical)+'\n')
if __name__=='__main__':
    path=D/'Matching65.lean';s=path.read_text(encoding='utf-8')
    begin='-- BEGIN PHYSICAL DATA\n';end='-- END PHYSICAL DATA'
    a,b=s.split(begin);_,c=b.split(end);regenerated=a+begin+data()+end+c
    if '--write' in sys.argv:path.write_text(regenerated,encoding='utf-8')
    else:assert s==regenerated

"""Regenerate the physical Lean data from the explicit graph and capacity witness."""
from capacity import D,graph,ED
import json,sys
def split(ids):
    # A bipartite graph of maximum degree three embeds in a 3-regular
    # bipartite multigraph. Remove three perfect matchings.
    edges={}
    for i in ids:
        x,y=ED[i]
        if x.bit_count()%2:x,y=y,x
        edges.setdefault((x&63,y&63),[]).append(i)
    left=[];right=[]
    for v in range(64):
        left.extend([v]*(3-sum(len(vs) for (a,b),vs in edges.items() if a==v)))
        right.extend([v]*(3-sum(len(vs) for (a,b),vs in edges.items() if b==v)))
    for u,v in zip(left,right):edges.setdefault((u,v),[]).append(None)
    ans=[]
    for _ in range(3):
        mate={}
        def aug(x,seen):
            for (u,y),val in edges.items():
                if u!=x or not val or y in seen:continue
                seen.add(y)
                if y not in mate or aug(mate[y],seen):mate[y]=x;return True
            return False
        assert all(aug(x,set()) for x in range(64))
        part=[edges[x,y].pop() for y,x in sorted(mate.items())]
        ans.append(sorted(i for i in part if i is not None))
    return ans
def data():
    g,a,b=graph('alternate.edges');z=json.loads((D/'matching-capacity.json').read_text())
    sparse=lambda p:7*p[0]+(p[0]^p[1]).bit_length()-1
    word=lambda edges:sum(1<<sparse(e) for e in edges)
    parts=split(z['edges_by_capacity'][3]);lines=[]
    for i,part in enumerate(parts):
        pairs=[ED[v] for v in part];end={x for p in pairs for x in p}
        lines.append(f'def m{i} : List Nat := '+str(sorted(map(sparse,pairs))))
        lines.append(f'def rest{i} : List Nat := '+str(sorted(set(range(128))-end)))
    used=set(v for p in parts for v in p)
    rem=sorted(sparse(p) for p in a&b if ED.index(p) not in used)
    lines+=['def other : List Nat := '+str(rem),'def lower : Nat := '+hex(word(a)),'def upper : Nat := '+hex(word(b)),
           'def sample : Nat := '+hex(sum(1<<x for x in z['cover']))]
    return '\n'.join(lines)+'\n'
if __name__=='__main__':
    path=D/'Capacity66.lean';s=path.read_text(encoding='utf-8')
    a,b=s.split('-- BEGIN DATA\n');_,b=b.split('-- END DATA');t=a+'-- BEGIN DATA\n'+data()+'-- END DATA'+b
    if '--write' in sys.argv:path.write_text(t,encoding='utf-8')
    else:assert s==t

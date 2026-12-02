"""Offline physical verification using only the standard library and the bundled witnesses."""
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter,defaultdict
from hashlib import sha256
import gzip,json,os,resource,time,sys
P=Path(__file__).resolve().parent
def parse_file(path):
    rows=[tuple(map(int,l.split())) for l in path.read_bytes().splitlines()]
    assert len(rows)==len(set(rows));return set(rows)

def check(G,n):
    d=[0]*n
    for a,b in G:
        assert 0<=a<b<1<<n and (a^b).bit_count()==1;d[(a^b).bit_length()-1]+=1
    sizes=[]
    for i in range(n):
        f=1<<i
        l=sum(not (a&f) and not (b&f) for a,b in G)
        sizes.append([l,len(G)-d[i]-l])
    hist=[0]*5
    for x in range(1<<n):
        for i in range(n):
            for j in range(i):
                vi=1<<i;vj=1<<j
                if x&(vi|vj):continue
                walk=(x,x+vi,x+vi+vj,x+vj,x)
                hist[sum(tuple(sorted(e)) in G for e in zip(walk,walk[1:]))]+=1
    return d,sizes,hist

def frole(G):
    d,z,h=check(G,7);e=len(G);assert h[4]==0 and sum(h)==672
    axis=d.index(1539-5*e)
    dense=[i for i in range(7) if i!=axis and sorted(z[i])==[128,129]]
    ordinary=[i for i in range(7) if i!=axis and z[i]==[128,128]]
    assert len(dense)==len(ordinary)==3 and 246<=sum(z[axis])<=264
    return axis,dense,ordinary,z,d,h

def signature(G):
    a=[set() for _ in range(128)]
    for x,y in G:a[x].add(y);a[y].add(x)
    d=list(map(len,a))
    v=[sum(d[x] for x in ne) for ne in a];u=[sum(v[x] for x in ne) for ne in a]
    # Invariant under all graph isomorphisms; only tied types need the exact geometric test.
    return tuple(sorted(zip(d,v,u)))

def iso(g,h,roles):
    a,b=roles
    v=next(iter(g))[0]
    deg=lambda G,x:sum(x in e for e in G)
    sources=a[1]+a[2]+[a[0]]
    for dense in permutations(b[1]):
        for normal in permutations(b[2]):
            p=dict(zip(sources,list(dense)+list(normal)+[b[0]]))
            xy=[sum(1<<p[i] for i in range(7) if v>>i&1) for v in range(128)]
            # Unique large side on three dense normals fixes three translation bits.
            forced={p[i]:int(a[3][i].index(129)!=b[3][p[i]].index(129)) for i in a[1]}
            for shift in range(128):
                if any(((shift>>j)&1)!=z for j,z in forced.items()):continue
                if all(tuple(sorted((xy[x]^shift,xy[y]^shift))) in h for x,y in g):return True
    return False

def unate(G):
    out=[]
    for i in range(8):
        a=1<<i
        transitions=[]
        for j in range(8):
            if i==j:continue
            b=1<<j
            pairs=[((x,x+a) in G,(x+b,x+a+b) in G) for x in range(256) if not x&(a|b)]
            assert len(pairs)==64
            transitions.append([j,pairs.count((False,True)),pairs.count((True,False))])
        out.append(dict(axis=i,unate=all(x*y==0 for j,x,y in transitions),transitions=transitions))
    return out

def main(record):
    begin=time.monotonic();members=[];parts=[];classes=[];buckets=defaultdict(list);ties=0;weights=Counter()
    for line in (P/'spins.txt').read_text().splitlines():
        f=line.split()
        if f[0]!='word':continue
        e,h,t,w=map(int,f[1:5]);spin=f[5];removed=list(map(int,f[6:]))
        G=set()
        for x in range(128):
            sign=int(spin[x]);prefix=0
            for i in range(7):
                y=x^(1<<i)
                if x<y and (sign^prefix^int(spin[y])):G.add((x,y))
                prefix^=(x>>i)&1
        assert len(G)==w==e+len(removed)
        for m in removed:
            x,i=divmod(m,8);G.remove((x,x^(1<<i)))
        role=frole(G);assert role[0]==h
        key=signature(G);hit=False
        for j in buckets[key]:
            ties+=1
            if iso(G,members[j],(role,parts[j])):hit=True;break
        if not hit:buckets[key].append(len(members));classes.append(len(members));weights[e]+=1
        members.append(G);parts.append(role)
    pstat=json.loads((P/'pair.json').read_bytes())['checked']
    assert sorted(weights.items())==list(map(tuple,pstat['class_counts']))
    for e in (298,299,300):
        assert parse_file(P/f'layer{e}.edges')==next(G for G in members if len(G)==e)
    tests={}
    for path in sorted(P.glob('*.edges')):
        if path.name.startswith('layer'):continue
        G=parse_file(path);d,z,h=check(G,8)
        assert sum(h)==1792 and d[:7]==[85]*6+[88]
        nonnegative=path.name!='A-with-squares.edges'
        assert (h[4]==0)==nonnegative
        assert len(G)==(674 if nonnegative else 683)
        for v in range(2):
            layer={(a%128,b%128) for a,b in G if a//128==b//128==v}
            assert frole(layer)[0]==6
        tests[path.name]=dict(edges=len(G),direction=d,all_squares=h,unate=unate(G),sha256=sha256(path.read_bytes()).hexdigest())
        if len(G)==683:
            quad=[]
            for i,j in combinations((0,1,2,3,4,5,7),2):
                tab=[sum((a>>i&1,a>>j&1)==(b>>i&1,b>>j&1)==(s,t)
                         for a,b in G) for s in (0,1) for t in (0,1)]
                quad.append([i,j,tab])
            assert sum(sorted(tab)==[128,128,128,129] for i,j,tab in quad)==7
            tests[path.name]['light_pair_quadrants']=quad
    facts=dict(labelled=len(members),physical_edge_sets=len(set(map(frozenset,members))),
               orbit_counts=sorted(weights.items()),exact_geometric_comparisons=ties,Q8=tests)
    facts=json.loads(json.dumps(facts));cost=dict(cpu=round(time.process_time(),3),wall=round(time.monotonic()-begin,3),peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if record:(P/'audit.json').write_text(json.dumps(dict(checked=facts,cost=cost),separators=(',',':'))+'\n')
    else:assert json.loads((P/'audit.json').read_bytes())['checked']==facts
    print(facts['orbit_counts'],ties,[(k,[r['axis'] for r in v['unate'] if r['unate']]) for k,v in tests.items()],cost)
if __name__=='__main__':main('--record' in sys.argv)

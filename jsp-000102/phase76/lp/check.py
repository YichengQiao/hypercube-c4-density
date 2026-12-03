"""Check the physical quantities in each ordered pair of directions."""
import hashlib
import itertools
import json
import time
from pathlib import Path

HERE=Path(__file__).resolve().parent
axes=[1<<i for i in range(8)]
V=range(256)
cube={(x,x|a) for x in V for a in axes if not x&a}

def check(G):
    assert G<=cube
    def at(x,d):
        return (x&~d,x|d) in G
    squares=0
    for h,j in itertools.combinations(axes,2):
        for x in V:
            if x&(h|j): continue
            assert not (at(x,h) and at(x|j,h) and at(x,j) and at(x|h,j))
            squares+=1
    assert squares==1792
    gaps=[]
    for h,j in itertools.permutations(axes,2):
        sites={x for x in V if not x&(h|j)}
        I={x for x in sites if not at(x,h) or not at(x|j,h)}
        S=len(I)
        delta={x:1+int(x in I)-at(x,j)-at(x|h,j) for x in sites}
        assert min(delta.values())>=0
        labels=(0,h,j,h|j)
        dirs=set(axes)-{h,j}
        O={(x,d):{c for c in labels if not at(x|c,d)}
           for x in sites for d in dirs}
        L=sum((y^x) in dirs for x,y in G)
        assert 2*L==sum(4-len(o) for o in O.values())
        R=price=exceptions=diagonal=0
        for x in sites:
            ds=[d for d in dirs if (x^d) in I]
            r=len(ds)
            ns={c:sum(c in O[x,d] for d in ds) for c in labels}
            t=sum(ns.values())
            P=(r-1)*(r-t)+sum(v*(v-1)//2 for v in ns.values())
            physical=0
            for a,b in itertools.combinations(ds,2):
                y=x^a^b
                left=O[x,a]|O[x,b]
                right=O[y,a]|O[y,b]
                assert len(left|right)==4
                physical+=2-len(left)
            assert P==physical
            if x in I:
                bad=[d for d in ds if not O[x,d]]
                assert all(delta[x]+delta[x^d]>=2 for d in bad)
                assert r<=P+2*t+len(bad)
                price+=t
            else:
                red=h if at(x|h,j) else 0
                bad=[d for d in ds if not (at(x|red,j) and at((x^d)|red,j))]
                assert all(delta[x]+delta[x^d]>=1 for d in bad)
                assert r-len(bad)<=ns[red]+ns[red|j]
                assert r-2<=P+4*(t-r)+3*len(bad)
                assert all(len(O[x,d])>=2 for d in dirs if (x^d) not in I)
                price+=2*(t-r)
            R+=r
            exceptions+=len(bad)
            diagonal+=P
        D=sum(delta.values())
        assert R==6*S and diagonal<=0 and exceptions<=6*D
        assert price<=2*(384+6*S-L)
        gap=832+8*S+9*D-2*L
        assert gap>=0
        gaps.append(gap)
        H={x for x in V if not x&h and not at(x,h)}
        diff=len(H^{x^j for x in H})
        assert 2*S==len(H)+diff//2 and diff%2==0
    return dict(edges=len(G),squares=squares,ordered_pairs=len(gaps),min_gap=min(gaps))

def main():
    if not __debug__: raise RuntimeError('Run Python without -O')
    start=time.process_time()
    data={}
    for rel,e in [('phase75/plus/audit/outside.edges',679),
                  ('phase74/walk/A682.edges',682),('phase75/mixed/n5.edges',682)]:
        buf=(HERE.parents[1]/rel).read_bytes()
        pairs=[tuple(sorted(map(int,ln.split()))) for ln in buf.splitlines()]
        assert len(pairs)==len(set(pairs))==e
        data[rel]=dict(sha256=hashlib.sha256(buf).hexdigest(),**check(set(pairs)))
    data['empty']=check(set())
    data['even_lower_weight']=check({(x,y) for x,y in cube if x.bit_count()%2==0})
    try: check({(0,1),(0,2),(1,3),(2,3)})
    except AssertionError: pass
    else: raise ValueError('accepted a square')
    print(json.dumps(dict(checked=data,rejected_square=True,cpu_seconds=time.process_time()-start),indent=2))

if __name__=='__main__': main()

"""Independent opposite-facet enumeration for the weight-capped Q6 and Q7 lift."""
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import resource
import time

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/"lift"
CAP=80000000000000


@cache
def edges(n):
    return tuple((x,x+2**j) for j in range(n) for x in range(2**n) if not x>>j&1)


def mapper(targets):
    # Group the bits with identical displacement. The generated integer constants
    # come solely from the locally constructed cube positions.
    shifted=defaultdict(int)
    for i,q in enumerate(targets):
        if q is not None:shifted[q-i]|=1<<i
    terms=[]
    for d,mask in shifted.items():
        term=f"(x&{mask})"
        if d:term=f"({term}{'<<' if d>0 else '>>'}{abs(d)})"
        terms.append(term)
    return eval("lambda x:"+"|".join(terms),{"__builtins__":{}})


@cache
def geom(n):
    E=edges(n);lookup={e:i for i,e in enumerate(E)}
    low={e:i for i,e in enumerate(edges(n-1))}
    flips=[lambda x,i=i:x^(1<<i) for i in range(n)]
    swaps=[lambda x,i=i:x^(3<<i) if ((x>>i)^(x>>(i+1)))&1 else x for i in range(n-1)]
    group=[mapper([lookup[tuple(sorted((f(a),f(b))))] for a,b in E]) for f in flips+swaps]
    sub=[];expand=[];domain=[]
    for i in range(n):
        mask=(1<<i)-1
        rem=lambda v:(v&mask)|((v>>(i+1))<<i)
        for b in range(2):
            sub.append(mapper([low[rem(u),rem(v)] if (u>>i)&1==b and (v>>i)&1==b else None
                               for u,v in E]))
            indices=[v for v in range(1<<n) if (v>>i)&1==b]
            expand.append(mapper(indices))
            domain.append(sum(1<<v for v in indices))
    return group,sub,expand,domain


def orbit(n,x):
    generators=geom(n)[0];seen={x};queue=[x]
    for word in queue:
        for f in generators:
            y=f(word)
            if y not in seen:seen.add(y);queue.append(y)
    return seen


def join(n,a,b,c):
    block=1<<(n-2);mask=(1<<block)-1;word=c<<((n-1)*2*block)
    for i in range(n-1):
        word|=(((a>>(i*block))&mask)|(((b>>(i*block))&mask)<<block))<<(2*i*block)
    return word


def source5():
    # The authored Q4 edge ordering uses axis zero first and then the odd
    # parity-of-bit-zero half before the even half on the other three axes.
    physical=sorted(edges(4),key=lambda e:((0,0,0,e[0]) if e[1]-e[0]==1
                                           else (1,1-(e[0]&1),e[1]-e[0],e[0])))
    convert=mapper([edges(4).index(e) for e in physical])
    raw=json.loads((SOURCE/"five.json").read_bytes())["checked"]
    assert raw["cutoff"]==CAP and len(raw["witnesses"])==219
    return [(s,join(5,convert(a),convert(b),c)) for s,a,b,c in raw["witnesses"]]


def no_squares(n,w):
    chosen={e for i,e in enumerate(edges(n)) if w>>i&1}
    for i,j in combinations(range(n),2):
        a,b=1<<i,1<<j
        for x in range(1<<n):
            if x&(a|b):continue
            if {(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)}<=chosen:return False
    return True


def solve(n,rows):
    # n-dimensional known facets are assembled into an (n+1)-cube.
    label={};anchors=[]
    for score,word in sorted(rows):
        assert 0<=score<CAP
        if word in label:
            assert label[word]==score;continue
        images=orbit(n,word)
        assert label.keys().isdisjoint(images)
        for y in images:label[y]=score
        if (2*n+2)*score<CAP:anchors.append((score,word))
    _,sub,expand,domains=geom(n)
    bridge_start=(n-1)*(1<<(n-1))
    # Once opposite large facets A and B are fixed, a side facet can be
    # occupied precisely by bridges listed against its pair of induced faces.
    table=defaultdict(lambda:defaultdict(list))
    for word,price in label.items():
        table[sub[-2](word)][sub[-1](word)].append((word>>bridge_start,price))
    trials=filtered=complete=0;states=0;hits={};footprint={}
    for sa,A in anchors:
        arest=[f(A) for f in sub]
        order=sorted(range(2*n),key=lambda k:len(table[arest[k]]))
        pivot=order[0];allowed=table[arest[pivot]]
        for B,sb in label.items():
            if sb<sa or sb+(2*n+1)*sa>=CAP:continue
            trials+=1
            first=allowed.get(sub[pivot](B))
            if first is None:continue
            filtered+=1;sections=[(pivot,first)]
            for k in order[1:]:
                opts=table[arest[k]].get(sub[k](B))
                if opts is None:break
                sections.append((k,opts))
            else:
                complete+=1
                # Intersection of partial assignments to crossing-edge bits.
                # At step k, retain all agreed bits of the k assigned sides.
                sections.sort(key=lambda pair:len(pair[1]))
                partial=[(0,sa+sb)];assigned=0
                for h,(k,options) in enumerate(sections):
                    fresh=[];overlap=assigned&domains[k]
                    coded=[(expand[k](pattern),fee) for pattern,fee in options if fee>=sa]
                    for w,fee in partial:
                        for b,extra in coded:
                            if ((w^b)&overlap) or fee+extra+(2*n-h-1)*sa>=CAP:continue
                            fresh.append((w|b,fee+extra))
                    assigned|=domains[k];partial=fresh;states+=len(fresh)
                    if not partial:break
                for crossing,score in partial:
                    assert assigned==(1<<(1<<n))-1
                    g=join(n+1,A,B,crossing)
                    assert no_squares(n+1,g)
                    assert sum(label[face(g)] for face in geom(n+1)[1])==score
                    previous=hits.setdefault(g,score);assert previous==score
    # For the next lift use our own orbit representatives only.
    representatives=[];allhits=set(hits)
    while allhits:
        w=next(iter(allhits));o=orbit(n+1,w);members=allhits&o
        s=hits[w];assert all(hits[v]==s for v in members)
        representatives.append((s,min(o)));footprint[str(s)]=len(o);allhits-=members
    representatives.sort()
    info=dict(source_dimension=n,labelled=len(label),anchors=len(anchors),opposite_pairs_scanned=trials,
              after_first_face=filtered,all_2n_face_domains_nonempty=complete,compatible_partial_states=states,
              hits=len(hits),raw_score_multiplicities=sorted(Counter(hits.values()).items()),
              canonical=representatives,orbit_sizes_by_score=footprint)
    return representatives,info


def canonical_archive(n):
    obj=json.loads((SOURCE/f"glue{n}.json").read_bytes())["checked"]
    assert obj["cutoff"]==CAP
    raw=obj["representatives"]
    return sorted({(s,min(orbit(n,w))) for s,w in raw}),sorted(Counter(s for s,w in raw).items())


def main():
    p=argparse.ArgumentParser();p.add_argument("--out",type=Path);a=p.parse_args()
    cpu=time.process_time();wall=time.perf_counter()
    six,log6=solve(5,source5())
    seven,log7=solve(6,six)
    assert (six,log6["raw_score_multiplicities"])==canonical_archive(6)
    assert (seven,log7["raw_score_multiplicities"])==canonical_archive(7)
    assert len(six)==3 and not seven
    info=dict(cutoff=CAP,input_sha256=sha256((SOURCE/"five.json").read_bytes()).hexdigest(),
              q6=log6,q7=log7,archive_agrees=True,cpu=time.process_time()-cpu,wall=time.perf_counter()-wall,
              max_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if a.out:a.out.write_text(json.dumps(info,indent=1)+"\n")
    print(info)


if __name__=="__main__":main()

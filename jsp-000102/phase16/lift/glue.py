"""Glue two side facets at a time by exact restrictions in axis-major edge order."""
from collections import defaultdict
from functools import cache
from itertools import permutations
from pathlib import Path
import argparse,json,time
HERE=Path(__file__).resolve().parent
read=lambda p:json.loads(p.read_bytes())


@cache
def edges(d):
    return [(v,v^(1<<j)) for j in range(d) for v in range(1<<d) if not v&(1<<j)]


def source_edges():
    return ([(u,u+1) for u in range(0,16,2)]+[(u,u^j) for b in (1,0) for j in (2,4,8)
                                               for u in range(b,16,2) if not u&j])


def bits(w):
    while w:
        bit=w&-w
        yield bit.bit_length()-1
        w-=bit


def mapped(w,index):
    return sum(1<<index[k] for k in bits(w))


def transform_map(d,f):
    ix={e:j for j,e in enumerate(edges(d))}
    return [ix[tuple(sorted((f(u),f(v))))] for u,v in edges(d)]


def translate_tables(index):
    tabs=[]
    for b in range(0,len(index),8):
        row=[0]*256
        for j in range(1,256):
            at=(j&-j).bit_length()-1
            row[j]=row[j&(j-1)] | (1<<index[b+at] if b+at<len(index) and index[b+at]>=0 else 0)
        tabs.append(row)
    return tabs


def project(w,tabs):
    y=0
    for t in tabs:
        y|=t[w&255];w>>=8
    return y


def remove(v,j):
    low=(1<<j)-1
    return (v&low)|((v>>(j+1))<<j)


@cache
def maps(d):
    small={e:k for k,e in enumerate(edges(d-1))}
    def facet(u,v,j,b):
        if ((u>>j)&1)!=b or ((v>>j)&1)!=b:return -1
        return small[remove(u,j),remove(v,j)]
    subs=[translate_tables([facet(u,v,j,b) for u,v in edges(d)]) for j in range(d) for b in (0,1)]
    bridges=translate_tables([u if v-u==1<<(d-1) else -1 for u,v in edges(d)])
    perms=[transform_map(d,lambda v,p=p:sum(((v>>i)&1)<<q for i,q in enumerate(p))) for p in permutations(range(d))]
    flips=[translate_tables(transform_map(d,lambda v,j=j:v^(1<<j))) for j in range(d)]
    return subs,bridges,perms,flips


def orbit(d,w):
    _,_,perms,flips=maps(d)
    labels={mapped(w,p) for p in perms}
    for t in flips:
        labels.update([project(x,t) for x in labels])
    return labels


def join(d,low,high,bridge):
    # Sections low/high are (d-1)-cubes in axis-major order.
    lowids={e:i for i,e in enumerate(edges(d-1))}
    top=1<<(d-1)
    word=0
    for j,(u,v) in enumerate(edges(d)):
        if v-u==top:x=(bridge>>u)&1
        elif u&top:x=(high>>lowids[u-top,v-top])&1
        else:x=(low>>lowids[u,v])&1
        word|=x<<j
    return word


def source(d):
    ix={e:i for i,e in enumerate(edges(4))}
    rel=[ix[e] for e in source_edges()]
    if d==4:
        r=read(HERE/"cheap.json")["rows"]
        return [(s//(1<<40),mapped(w,rel)) for s,w in r],r[-1][0]//(1<<40)
    if d==5:
        r=read(HERE/"five.json")["checked"]
        return [(s,join(5,mapped(a,rel),mapped(b,rel),w)) for s,a,b,w in r["witnesses"]],r["cutoff"]
    r=read(HERE/f"glue{d}.json")["checked"]
    return [tuple(p) for p in r["representatives"]],r["cutoff"]


def run(d,cap):
    rows,limit=source(d)
    assert 0<cap<=limit
    subs,bridge,*_=maps(d)
    byword={};reps=[]
    for s,w in sorted(rows):
        if s>=cap:break
        if w in byword:
            assert byword[w]==s
            continue
        labels=orbit(d,w)
        assert byword.keys().isdisjoint(labels)
        byword.update(dict.fromkeys(labels,s))
        reps.append((s,min(labels)))
    # Fix a least-cost bottom facet A. A further pair of opposite side
    # facets determines the crossing mask and two restrictions of the top.
    one=defaultdict(list);both=defaultdict(list)
    for word,s in byword.items():
        left=project(word,subs[-2]);right=project(word,subs[-1])
        conn=project(word,bridge)
        one[left].append((right,conn,s))
        both[left,right].append((word,s))
    vertex_bits=1<<(d-1)
    vprojs=[translate_tables([remove(v,j//2) if (v>>(j//2))&1==j%2 else -1 for v in range(1<<d)]) for j in range(2*d)]
    def unproject(w,j,b):
        low=(1<<j)-1
        return sum(1<<((v&low)|((v&~low)<<1)|(b<<j)) for v in bits(w))
    @cache
    def top_lookup(j,left,right):
        # A permutation sends axis j to the final position, preserving the
        # relative order of all other directions; invert it to recover B.
        order=[k for k in range(d) if k!=j]+[j]
        back=transform_map(d,lambda v:sum(((v>>k)&1)<<q for k,q in enumerate(order)))
        return [(mapped(w,back),s) for w,s in both.get((left,right),())]
    @cache
    def halves(down,up,via):
        return byword.get(join(d,down,up,via),cap)
    solutions={};anchors=0;sidepairs=0;extensions=0;hits=0
    for sa,a in reps:
        if 2*(d+1)*sa>=cap:continue
        anchors+=1
        sub=[project(a,t) for t in subs]
        cand=[[r for r in one.get(x,()) if r[-1]>=sa] for x in sub]
        j=min(range(d),key=lambda j:len(cand[2*j])*len(cand[2*j+1]))
        for x,wx,sx in cand[2*j]:
            for y,wy,sy in cand[2*j+1]:
                if sx+sy+2*d*sa>=cap:continue
                sidepairs+=1
                for b,sb in top_lookup(j,x,y):
                    if sb<sa:continue
                    price=sa+sx+sy+sb
                    if price+(2*d-2)*sa>=cap:continue
                    extensions+=1
                    crossing=unproject(wx,j,0)|unproject(wy,j,1)
                    for h in range(2*d):
                        if h//2==j:continue
                        k=halves(sub[h],project(b,subs[h]),project(crossing,vprojs[h]))
                        if k<sa:price=cap;break
                        price+=k
                        if price>=cap:break
                    if price>=cap:continue
                    w=join(d+1,a,b,crossing)
                    assert solutions.setdefault(w,price)==price
                    hits+=1
    # Do not expand the (d+1)-cube orbit here. Multiple representatives per
    # orbit are allowed; they are deduplicated when used by the next level.
    return dict(dimension=d+1,cutoff=cap,labelled_inputs=len(byword),input_orbits=len(reps),
                anchors=anchors,side_pairs=sidepairs,top_trials=extensions,hits=hits,
                representatives=sorted((s,w) for w,s in solutions.items()))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--dim",type=int,required=True)
    p.add_argument("--cap",type=int)
    p.add_argument("--out",type=Path)
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    path=a.out or HERE/f"glue{a.dim}.json"
    cap=a.cap or read(path)["checked"]["cutoff"]
    start=time.process_time();wall=time.perf_counter()
    r=run(a.dim-1,cap)
    r=json.loads(json.dumps(r))
    result=dict(checked=r,cpu_s=time.process_time()-start,wall_s=time.perf_counter()-wall)
    if a.save:path.write_text(json.dumps(result,indent=2)+"\n")
    else:assert r==read(path)["checked"]
    print({k:v for k,v in r.items() if k!="representatives"},len(r["representatives"]),result["cpu_s"])

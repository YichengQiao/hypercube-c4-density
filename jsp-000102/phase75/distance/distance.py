"""Independent calculation of the least number of removals for odd shores."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import argparse,time,json,hashlib,gzip
D=Path(__file__).resolve().parent
J=D.parents[1]
def edge(x,y):return (min(x,y),max(x,y))
def gauge(x,y):return (x&((x^y)-1)).bit_count()%2
def label(g,n):
    near=[[]for _ in range(1<<n)]
    for x,y in sorted(g):
        near[x].append(y);near[y].append(x)
    pot={};parent={};order=[]
    for root in range(1<<n):
        if root in pot:continue
        pot[root]=0;todo=[root]
        for x in todo:
            for y in near[x]:
                if y not in pot:
                    pot[y]=pot[x]^gauge(x,y)^1
                    parent[y]=x;order.append(y);todo.append(y)
    failures={e for e in g if pot[e[0]]^pot[e[1]]==gauge(*e)}
    return pot,parent,order,failures

def solve(g,n):
    pot,pr,order,wrong=label(g,n)
    if not wrong:return []
    tree={edge(x,y)for x,y in pr.items()};cols={};h=[0]*(1<<n);target=0
    for i,e in enumerate(sorted(g-tree)):
        b=1<<i;cols[e]=b
        x,y=e;h[x]^=b;h[y]^=b
        if e in wrong:target^=b
    assert target and not (wrong & tree)
    for y in reversed(order):
        x=pr[y];cols[edge(x,y)]=h[y];h[x]^=h[y]
    lookup={b:e for e,b in cols.items()}
    if target in lookup:return [lookup[target]]
    for e,b in cols.items():
        if target^b in lookup:return [e,lookup[target^b]]
    return None

def basic(n):
    es=sorted((x,x^(1<<d))for d in range(n)for x in range(1<<n) if not x>>d&1)
    fs=[]
    for i,j in combinations(range(n),2):
        a,b=1<<i,1<<j
        for x in range(1<<n):
            if x&(a|b):continue
            fs.append((a|b,{(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)}))
    return es,fs
def test3():
    es,fs=basic(3);fm=[sum(1<<es.index(e)for e in f) for _,f in fs]
    odd=[v for v in range(4096) if all((v&f).bit_count()%2 for f in fm)]
    assert len(odd)==128
    counts=Counter()
    for v in range(4096):
        g={e for j,e in enumerate(es)if v>>j&1}
        exact=min((v&~t).bit_count()for t in odd)
        d=solve(g,3)
        assert (3 if d is None else len(d))==min(exact,3)
        if d is not None:assert not label(g-set(d),3)[3]
        counts[exact]+=1
    return sorted(counts.items())

es,faces=basic(8);universe=set(es)
def actual(edges):
    g=set(edges)
    assert len(g)==len(edges)==682 and g<=universe
    assert not any(f<=g for _,f in faces)
    result=[];details=[]
    for k in range(8):
        interior={e for e in g if e[0]^e[1]!=1<<k}
        gone=solve(interior,8)
        result.append(3 if gone is None else len(gone))
        if gone is not None:
            pot,_,_,wrong=label(interior-set(gone),8)
            assert not wrong
            r={e for e in es if e[0]^e[1]!=1<<k and gauge(*e)^pot[e[0]]^pot[e[1]]}
            assert interior-r==set(gone)
            assert all(len(f&r)%2 for pair,f in faces if not pair>>k&1)
            # The vertical squares may be full. Crossing edges are untouched.
            details.append([k,gone,sorted(r-interior)])
    return dict(classification=result,repairs=details,even=sum(1-len(f&g)%2 for _,f in faces))

def initial():
    return ["../verification/q8_odd_square_682.json","phase64/layers/control.edges"]+[
       "phase74/walk/"+s+".edges"for s in ("A682","D682","nonodd")]
def catalog():
    paths={s for s in initial()}
    for d in range(1,75):
        for p in (J/("phase%d"%d)).glob("*/*.edges"):
            if p.parent.name[:1]!="."and p.stat().st_size<30000:
                if len([s for s in p.read_text().splitlines()if s and not s.startswith("#")])==682:
                    paths.add(p.relative_to(J).as_posix())
    for p in (J.parent/"verification").glob("*.edges"):paths.add("../verification/"+p.name)
    paths.add("phase50/construct/catalogue.json.gz")
    return sorted(paths)
def read(paths):
    for s in paths:
        p=J/s
        if p.suffix==".edges":
            pairs=[tuple(map(int,l.split())) for l in p.read_text().splitlines()if l and not l.startswith("#")]
        elif p.suffix==".gz":
            for i,(*_,field)in enumerate(json.loads(gzip.decompress(p.read_bytes()))):
                word=int.from_bytes(bytes.fromhex(field),'little')
                yield s+"#"+str(i),[e for k,e in enumerate(es)if word>>k&1]
            continue
        else:pairs=list(map(tuple,json.loads(p.read_text())["edges"]))
        yield s,pairs

def main(o):
    t=time.process_time();hist=test3();data={};aliases={}
    paths=catalog() if o.archive and o.record else initial()
    receipt=D/("archive.json" if o.archive else "checked.json")
    if o.archive and not o.record:paths=json.loads(receipt.read_text())["checked"]["paths"]
    for s,edges in read(paths):
        key=hashlib.sha256(bytes(v for e in sorted(edges)for v in e)).hexdigest()
        if key not in data:data[key]=actual(edges)
        aliases[s]=key
    summary=sorted(Counter(min(r['classification'])for r in data.values()).items())
    side=sorted(Counter(i for r in data.values()for i in r['classification']).items())
    print("records / unique / minimum classes / axes",len(aliases),len(data),summary,side)
    obj=dict(paths=paths,three=hist,aliases=aliases,classes=data,summary=summary,axis=side)
    text=json.dumps(dict(checked=obj,cpu_seconds=time.process_time()-t),sort_keys=True,separators=(',',':'))
    if o.record:receipt.write_text(text+'\n')
    else:assert json.loads(text)['checked']==json.loads(receipt.read_text())['checked']
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--archive',action='store_true');p.add_argument('--record',action='store_true')
    main(p.parse_args())

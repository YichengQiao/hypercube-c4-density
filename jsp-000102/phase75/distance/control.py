"""Construct a dense graph outside the one-removal class on every cut."""
from distance import *
def seed():return set(next(read(initial()[2:3]))[1])
LONE=(165,167)
def find():
    g=seed();allowed=set(e for e in universe-g if e[1]^e[0]!=2 and e!=(37,165))
    planes={e:[]for e in allowed}
    for _,r in faces:
        for e in r&allowed:planes[e].append((r-g,(r&g)-{LONE}))
    for maxDel in range(3,8):
        for x,y in combinations(sorted(allowed),2):
            if x[0]^x[1]==y[0]^y[1]:continue
            px=[a for need,a in planes[x]if len(need)==1]
            py=[a for need,a in planes[y]if len(need)==1]
            if max(len(px),len(py))>maxDel:continue
            if len(px)+len(py)-len(set().union(*px)&set().union(*py))>maxDel:continue
            whole=px+py+[a for need,a in planes[x]if need=={x,y}]
            def go(rest,taken):
                if not rest:
                    result=g|{x,y};result-=taken
                    for k in range(8):
                        gone=solve({e for e in result if e[0]^e[1]!=1<<k},8)
                        if gone is not None and len(gone)<2:return
                    yield result
                elif len(taken)<maxDel:
                    for e in sorted(min(rest,key=len)):
                        yield from go([a for a in rest if e not in a],taken|{e})
            for out in go(whole,set()):return out
    raise ValueError("no control")

def cycles(g,base,k):
    # A different certificate. For each introduced horizontal edge, find a
    # disjoint path in the selected edges that were already in the all-odd base.
    incident=[set()for _ in range(256)]
    for x,y in g&base:
        if x^y==1<<k:continue
        incident[x].add(y);incident[y].add(x)
    changed=sorted(e for e in g-base if e[0]^e[1]!=1<<k)
    used=set();out=[]
    for a,b in changed:
        queue=[a];pr={a:None}
        for x in queue:
            if x==b:break
            for y in sorted(incident[x]):
                if y not in pr and edge(x,y)not in used:
                    queue.append(y);pr[y]=x
        path=[b]
        while path[-1]!=a:path.append(pr[path[-1]])
        out.append(path)
        used.update(edge(x,y)for x,y in zip(path,path[1:]+path[:1]))
    return out

def verify(g,base,k,seq):
    used=set()
    for path in seq:
        assert len(set(path))==len(path)
        walk={edge(x,y)for x,y in zip(path,path[1:]+path[:1])}
        assert walk<=g and not walk & used and len(walk)==len(path)
        assert all(x^y!=1<<k for x,y in walk)
        assert len(walk-base)%2==1
        used|=walk
    assert len(seq)==sum(x^y!=1<<k for x,y in g-base)>=2
    v=solve({e for e in g if e[0]^e[1]!=1<<k},8)
    assert (3 if v is None else len(v))==len(seq)

def main(o):
    t=time.process_time();file=D/"control.json"
    orig=seed();base=orig-{LONE}|{(37,165)}
    assert all(len(base&f)%2 for _,f in faces)
    if o.record:g=find()
    else:
        rec=json.loads(file.read_text())["checked"]
        g=orig|set(map(tuple,rec["add"]));g-=set(map(tuple,rec["remove"]))
    assert g<=universe and len(g)>=660 and all(not f<=g for _,f in faces)
    seq=[]
    for k in range(8):
        ref=base if k not in (3,6) else base^{e for e in es if 37 in e}
        assert all(len(ref&f)%2 for _,f in faces)
        v=cycles(g,ref,k)
        verify(g,ref,k,v)
        seq.append(v)
    data=dict(n=len(g),add=sorted(g-orig),remove=sorted(orig-g),cycles=seq,
              distances=list(map(len,seq)),even=sum(len(g&f)%2==0 for _,f in faces),
              sha256=hashlib.sha256(bytes(v for e in sorted(g)for v in e)).hexdigest())
    if o.emit:o.emit.write_text("".join(f"{x} {y}\n"for x,y in sorted(g)))
    data=json.loads(json.dumps(data))
    obj=dict(checked=data,cpu_s=time.process_time()-t)
    print(data["n"],data["add"],data["remove"],data["even"],data["distances"],obj["cpu_s"])
    if o.record:file.write_text(json.dumps(obj,indent=2)+"\n")
    else:assert data==rec
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--emit",type=Path);p.add_argument('--record',action='store_true');main(p.parse_args())

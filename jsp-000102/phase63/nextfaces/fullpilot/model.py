"""Exact profile A over two fully labelled Q7 layers and a fixed 40-hole heavy mask."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip,json
HERE=Path(__file__).resolve().parent
PHASE=HERE.parents[1]
ROOT=PHASE.parents[1]
CAPFILE=PHASE/"transfer/caps.txt"
PIN="b6429abc60ae9e8d72cae126a2191ed8436fa2e4add2ce7015ccf70a4f0f888b"


def base():
    ledger=json.loads(gzip.decompress((PHASE/"rank2/dual-open.json.gz").read_bytes()))
    spec=json.loads((PHASE/"rank2/count.json").read_bytes())["checked"]["classes"][6]
    assert spec["weights"]==[4,4,6]
    P=[0]
    for k in spec["physical_axes"]: P += [p^k for p in P]
    assert [x for x in range(128) if P[x]==0]==spec["space"]
    found=[]
    for global_id,(typ,s,orbit) in enumerate(ledger):
        if typ!=6:continue
        h=int(s,16);m=sum((h>>v&1)<<x for x,v in enumerate(P))
        assert m.bit_count()==40
        found.append((global_id,s,orbit,m))
    assert len(found)==41
    return found


@lru_cache(None)
def geometry():
    es=[(x,x+(1<<i)) for i in range(7) for x in range(128) if not x>>i&1]
    ids={p:i for i,p in enumerate(es)}
    fs=[]
    for a,b in combinations([1<<i for i in range(7)],2):
        for x in range(128):
            if x&(a|b):continue
            fs.append([ids[x,x+a],ids[x,x+b],ids[x+b,x+a+b],ids[x+a,x+a+b]])
    assert len(es)==448 and len(fs)==672
    return es,fs


@lru_cache(None)
def faces():
    es,_=geometry()
    result=[]
    for d in (2,3,4):
        for axes in combinations(range(7),d):
            u=sum(1<<i for i in axes)
            sub=[sum((v>>j&1)<<k for j,k in enumerate(axes)) for v in range(1<<d)]
            cells=[]
            for x in range(128):
                if x&u:continue
                group=[j for j,(v,w) in enumerate(es) if v&~u==x and w&~u==x]
                cells.append(([x+y for y in sub],group))
            result.append((axes,cells))
    return result


@lru_cache(None)
def capacities():
    data=CAPFILE.read_bytes();assert sha256(data).hexdigest()==PIN
    return [None]+[list(map(int,l.split())) for l in data.splitlines() if l.strip()]


class Formula:
    def __init__(self):
        self.n=896;self.rows=[]

    def atmost(self,lits,k):
        # Sinz sequential counter. A grid position (i,j) asserts that the
        # first i literals contain at least j true ones.
        n=len(lits)
        if k>=n:return
        if k<0:self.rows.append([]);return
        if k==0:self.rows.extend([[-l] for l in lits]);return
        ids={}
        def var(i,j):
            if (i,j) not in ids:
                self.n+=1;ids[i,j]=self.n
            return ids[i,j]
        for t in range(n-k):
            self.rows.append([-lits[t],var(t+1,1)])
            for j in range(1,k+1):
                old=var(t+j,j)
                if t+1<n-k:self.rows.append([-old,var(t+j+1,j)])
                row=[-lits[t+j],-old]
                if j<k:row.append(var(t+j+1,j+1))
                self.rows.append(row)

    def atleast(self,ls,k):
        self.atmost([-v for v in ls],len(ls)-k)

    def dimacs(self):
        return (f"p cnf {self.n} {len(self.rows)}\n"+"".join(" ".join(map(str,r))+" 0\n" for r in self.rows)).encode()


def build(m,counts=(85,)*7,cut=0):
    es,fs=geometry();f=Formula();negative=[]
    for i,(x,y) in enumerate(es,1):
        j=448+i
        if not (m>>x|m>>y)&1:
            f.n+=1;s=f.n;f.rows.extend(([-i,-j],[i,j,s],[-i,-s],[-j,-s]));negative.append([s])
        else:negative.append([-i,-j])
    for sq in fs:
        for off in (1,449):f.rows.append([-e-off for e in sq])
    budgets=[]
    for a,g in enumerate(counts):
        ls=sum(negative[64*a:64*(a+1)],[]);k=len(ls)-g
        f.atmost(ls,k);f.atleast(ls,k);budgets.append(k)
    sizes=(f.n,len(f.rows))
    constraints=[]
    if cut>=0:
        caps=capacities()
        for axes,cells in faces():
            d=len(axes);cap=[]
            for verts,_ in cells:
                h=sum((m>>x&1)<<j for j,x in enumerate(verts));cap.append(caps[d][h])
            gap=sum(cap)-sum(counts[i] for i in axes)
            if gap>cut:continue
            constraints.append([axes,gap,cap])
            if gap<0:f.rows.append([]);continue
            for (_,idx),limit in zip(cells,cap):
                ls=[l for i in idx for l in negative[i]]
                amin=len(ls)-limit
                f.atleast(ls,amin)
                f.atmost(ls,amin+gap)
    return f,{"base_size":sizes,"augmented_size":[f.n,len(f.rows)],"loss_budgets":budgets,"partition_cuts":constraints}


def decode(m,bits):
    es,_=geometry()
    result={(x+128*t,y+128*t) for t in (0,1) for i,(x,y) in enumerate(es) if i+1+448*t in bits}
    result.update((x,x+128) for x in range(128) if not m>>x&1)
    return result


def graph_audit(edges):
    from collections import Counter
    assert all(0<=x<y<256 and (x^y).bit_count()==1 for x,y in edges)
    axes=Counter((y^x).bit_length()-1 for x,y in edges)
    bad=[]
    for x in range(256):
        for y in range(x+1,256):
            d=x^y
            if d.bit_count()!=2 or x&d:continue
            s=d&-d;u=x^s;v=y^s
            if {(x,u),(u,y),(v,y),(x,v)}<=edges:bad.append([x,u,y,v])
    return [axes[i] for i in range(8)],bad


if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description="Emit a complete exact-A CNF at a specified labelled forty-hole mask.")
    p.add_argument("row",type=int,choices=range(41))
    p.add_argument("--emit",type=Path,required=True)
    p.add_argument("--bare",action="store_true",help="Omit the redundant saturated-face constraints")
    a=p.parse_args();gid,w,weight,m=base()[a.row]
    f,meta=build(m,cut=-1 if a.bare else 0);raw=f.dimacs()
    if a.emit.exists() and a.emit.read_bytes()!=raw:raise FileExistsError(a.emit)
    a.emit.write_bytes(raw)
    print(gid,w,f.n,len(f.rows),len(raw),sha256(raw).hexdigest())


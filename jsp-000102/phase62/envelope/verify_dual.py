"""Verify the 24 four-edit exclusions with physical index sets and Python integers.
No optimizer or third-party package is needed. Optionally export any Lean chart.
"""
import argparse
from array import array
from collections import defaultdict
import hashlib
from itertools import combinations,permutations
import json
from pathlib import Path
import sys
import time

HERE=Path(__file__).resolve().parent
vertices=range(128)
rank=int.bit_count
triples=[x for x in vertices if rank(x)==3]
fours=[x for x in vertices if rank(x)==4]
tcol={x:i for i,x in enumerate(triples)}
tariff=(21,15,11,9,9,11,15,21)
slots=[(x,k) for x in vertices for k in range(7) if not x>>k&1]
extrema={2:3,3:9,4:24,5:56,6:132,7:304}

def coverage(records):
    maps=[tuple(sum(1<<p[i] for i in range(7) if x>>i&1) for x in vertices) for p in permutations(range(7))]
    def orbit(row):return {tuple(sorted(p[x] for x in row)) for p in maps}
    shadow={q:{x for x in triples if x&q==x} for q in fours}
    shadows={q:sum(1<<tcol[x] for x in shadow[q]) for q in fours}
    tables=[]
    for n in range(1,6):
        expected=set()
        for family in combinations(fours,n):
            u=0
            for x in family:u|=shadows[x]
            if u.bit_count()+n<=15:expected.add(family)
        got=set()
        for row in records:
            if len(row["fours"])!=n:continue
            o=orbit(row["fours"]);assert not got&o
            got.update(o)
        assert got==expected
        tables.append(len(got))
    possible=[x for x in vertices if rank(x)<=3]
    expensive={es for es in combinations(possible,4) if sum(tariff[rank(x)] for x in es)>=60}
    got=set()
    for row in records:
        if row["fours"]:continue
        o=orbit(row["exceptions"]);assert not got&o
        got.update(o)
    assert got==expensive
    return tables,len(got)

def combine(*items):
    row=defaultdict(int)
    for coefficient,term in items:
        for k,v in term.items():row[k]+=coefficient*v
    return {k:v for k,v in row.items() if v}

def physical(fam,exc):
    active=[x for x in vertices if rank(x)<4 or x in fam]
    ec={x:35+i for i,x in enumerate(active)}
    cap0=35+len(active)
    bounds=[(int(any(x&q==x for q in fam)),1) for x in triples]
    bounds.extend((0,1) if exc is None else (int(x in exc),int(x in exc)) for x in active)
    bounds.extend([(0,132)]*84)
    rows=[]
    def le(a,b):rows.append((a,b))
    def eq(a,b):le(a,b);le(combine((-1,a)),-b)
    eq({i:1 for i in tcol.values()},15-len(fam));eq({i:1 for i in ec.values()},4)
    le({ec[x]:-tariff[rank(x)] for x in active},147-(207-6*len(fam)))
    for x in triples:le({ec[x]:1,tcol[x]:-1},0)
    for k,(i,j) in enumerate(combinations(range(7),2)):
        cs={}
        for ab in range(4):
            c=cap0+4*k+ab;cs[c]=-1;unit={c:1}
            points=[x for x in active if 2*(x>>i&1)+(x>>j&1)==ab]
            static=sum(x not in tcol for x in points)
            extra={ec[x]:1 for x in points}
            moving={tcol[x]:1 for x in points if x in tcol}
            u=combine((1,moving),(-1,extra))
            le(combine((1,unit),(1,u)),144-static)
            le(combine((1,unit),(-4,u)),112+4*static)
            coef={x:4-rank(x)+rank(ab) for x in points}
            variable={tcol[x]:coef[x] for x in points if x in tcol}
            le(combine((1,unit),(-1,variable),(-1,extra)),112+sum(coef[x] for x in points if x not in tcol))
            if exc is not None:
                owned=set(points)-set(exc)
                const=0;internal=defaultdict(int)
                for x in owned:
                    for axis in range(7):
                        if x>>axis&1:continue
                        y=x^(1<<axis)
                        if y not in owned:continue
                        if x in tcol:internal[tcol[x]]+=1
                        elif y in tcol:internal[tcol[y]]+=1
                        else:const+=1
                le(combine((1,unit),(-4,u),(1,internal)),112+4*static-const)
        le(cs,-513)
    if exc is None:return rows,bounds
    first=len(bounds);bounds.extend([(0,2)]*448)
    variables=set(triples)-set(exc)
    fixed={x for x in active if x not in tcol and x not in exc}
    for j,(x,k) in enumerate(slots):
        pair={x,x^(1<<k)}
        alternatives={tcol[y]:1 for y in pair&variables} if not fixed&pair else {}
        le(combine((1,{first+j:1}),(-1,alternatives)),1+int(bool(fixed&pair)))
    for k in range(7):eq({first+j:1 for j,(x,a) in enumerate(slots) if a==k},85)
    for d in (2,3,4,5,6):
        for axes in combinations(range(7),d):
            mask=sum(1<<k for k in axes)
            for v in vertices:
                if v&mask:continue
                facet={x for x in vertices if x&~mask==v}
                col={first+j:1 for j,(x,k) in enumerate(slots) if x in facet and k in axes}
                le(col,2*extrema[d])
                le(combine((1,col),(-1,{tcol[x]:1 for x in facet&variables})),
                   extrema[d+1]-2**d+len(facet&fixed))
    return rows,bounds

def digest(rows,bounds):
    h=hashlib.sha256()
    def put(vals):
        a=array("q",vals)
        assert a.itemsize==8
        if sys.byteorder!="little":a.byteswap()
        h.update(a.tobytes())
    ix=[];weights=[];offsets=[0]
    for row,_ in rows:
        for j,w in sorted(row.items()):
            assert w
            ix.append(j);weights.append(w)
        offsets.append(len(ix))
    put([len(rows),len(bounds)]);put(offsets);put(ix);put(weights);put(b for _,b in rows)
    put(x for pair in bounds for x in pair)
    return h.hexdigest()

def audit(row, dest=None, idx=None):
    rows,bounds=physical(tuple(row["fours"]),row["exceptions"])
    assert [len(rows),len(bounds)]==[row["rows"],row["cols"]]
    assert digest(rows,bounds)==row["matrix_sha256"]
    bycol=defaultdict(list);rhs=0;active=[];seen=set()
    for j,w in row["terms"]:
        assert j not in seen and 0<=j<len(rows) and w>0
        seen.add(j)
        terms,b=rows[j];rhs+=b*w
        active.append([b,w,*[v for pair in sorted(terms.items()) for v in pair]])
        for k,c in terms.items():bycol[k].append(w*c)
    minimum=0;groups=[]
    for k,entries in sorted(bycol.items()):
        lo,hi=bounds[k]
        minimum+=min(lo*sum(entries),hi*sum(entries))
        groups.append([k,lo,hi,*entries])
    assert minimum-rhs==row["gap"]>0
    if dest:
        dest.mkdir(parents=True,exist_ok=True)
        for name,items in (("rows",active),("groups",groups)):
            (dest/(name+".txt")).write_bytes(b"".join((" ".join(map(str,q))+"\n").encode() for q in items))
        source=(HERE/"MatrixCase.txt").read_text(encoding="utf8").replace("CaseName",f"EnvelopeCase{idx:02}")
        (dest/f"EnvelopeCase{idx:02}.lean").write_bytes(source.encode("utf8"))
def main():
    p=argparse.ArgumentParser();p.add_argument("--export",type=Path);p.add_argument("--case",type=int)
    opts=p.parse_args();results=json.loads((HERE/"dual.json").read_bytes());assert len(results)==24
    begin=time.process_time()
    if opts.case is None:
        print("labelled admissible rank-four families and exception configurations",coverage(results))
    seq=range(len(results)) if opts.case is None else [opts.case]
    for i in seq:audit(results[i],opts.export/f"case{i:02}" if opts.export else None,i)
    print("checked",len(seq),"exact integer contradictions; CPU",round(time.process_time()-begin,3))
if __name__=="__main__":main()

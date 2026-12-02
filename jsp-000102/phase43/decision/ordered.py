"""Complete exact-683 cube instance modulo permutation of its eight physical axes."""
import argparse
import gzip
import hashlib
from itertools import combinations,product
import json
from pathlib import Path
import time

HERE=Path(__file__).resolve().parent
PARENT=HERE.parents[1]/"phase41/decision"
CAP=[104,192,288,384,448,528,608]
PARENT_HASH="88c0f085b2c1942cbb44a8a5cbc486cb2b54d4e31282a3cddc04d6fb52b6c580"


class Circuit:
    def __init__(self,top):
        self.top=top
        self.rows=[]
        self.gates=[]

    def gate(self,kind,inputs):
        self.top+=1;z=self.top
        self.gates.append((kind,tuple(inputs),z))
        for values in product((0,1),repeat=len(inputs)):
            if kind=="equal":value=values[0]==values[1]
            elif kind=="odd":value=sum(values)%2
            else:
                assert kind=="carry"
                value=sum(values)>=2
            self.rows.append([*[-v if a else v for v,a in zip(inputs,values)],z if value else -z])
        return z

    def count(self,words):
        buckets=[]
        for word in words:
            for j,v in enumerate(word):
                while len(buckets)<=j:buckets.append([])
                buckets[j].append(v)
        j=0
        while j<len(buckets):
            b=buckets[j]
            while len(b)>1:
                group=[b.pop() for _ in range(min(3,len(b)))]
                if j+1==len(buckets):buckets.append([])
                b.append(self.gate("odd",group));buckets[j+1].append(self.gate("carry",group))
            j+=1
        return [c[0] for c in buckets]

    def le_const(self,word,bound,guard=()):
        assert 0<=bound<1<<len(word)
        for j in range(len(word)):
            if not(bound>>j&1):
                self.rows.append([*guard,-word[j],*[-word[k] for k in range(j+1,len(word)) if bound>>k&1]])
        # For any first differing bit where the count exceeds the bound all earlier one bits
        # agree. Earlier unexpected one bits only make the same prohibition valid.

    def ordered(self,left,right):
        assert len(left)==len(right)
        eq=[self.gate("equal",[a,b]) for a,b in zip(left[1:],right[1:],strict=True)]
        for j,(a,b) in enumerate(zip(left,right,strict=True)):
            self.rows.append([a,-b,*[-e for e in eq[j:]]])


def markers(body,edge):
    ids={e:j for j,e in enumerate(edge,1)}
    faces={}
    for x in range(256):
        for i,j in combinations(range(8),2):
            if x&((1<<i)|(1<<j)):continue
            faces[tuple(sorted(ids[e] for e in [(x,i),(x,j),(x^(1<<i),j),(x^(1<<j),i)]))]=(i,j)
    truth={}
    for line in body.splitlines():
        raw=line.split()
        if len(raw)!=6:continue
        a,b,c,d,y=map(int,raw[:-1])
        if abs(y)<=1024 or max(abs(a),abs(b),abs(c),abs(d))>1024:continue
        es=tuple(sorted((a,b,c,d),key=abs));face=tuple(map(abs,es))
        if face not in faces:continue
        mask=sum(1<<k for k,v in enumerate(es) if v<0)
        if (mask.bit_count()%2==0)==(y>0):
            truth[face,abs(y)]=truth.get((face,abs(y)),0)|(1<<mask)
    tags={};groups=[[] for _ in range(8)]
    for (face,var),cover in truth.items():
        if cover==65535:
            assert face not in tags
            tags[face]=var
            for i in faces[face]:groups[i].append(var)
    assert len(tags)==len(set(tags.values()))==1792 and all(len(g)==448 for g in groups)
    return [sorted(g) for g in groups]


def suffix(top,body,dbits):
    edge=[(x,i) for x in range(256) for i in range(8) if not x>>i&1]
    cols=[[v for v,(_,j) in enumerate(edge,1) if j==i] for i in range(8)]
    net=Circuit(top)
    sums=[net.count([[v] for v in col]) for col in cols]
    for a,b in zip(sums,sums[1:]):net.ordered(a,b)
    pref=sums[0];net.le_const(pref,CAP[0])
    for j in range(1,7):
        pref=net.count([pref,sums[j]])
        net.le_const(pref,CAP[j])
    net.le_const(sums[2],95)
    sels=[]
    for group in markers(body,edge):
        word=net.count([[v] for v in group])
        net.top+=1;sels.append(net.top)
        net.le_const(word,9,[-sels[-1]])
    net.rows.append([*(-v if 51>>j&1 else v for j,v in enumerate(dbits)),*sels])
    return net,sums,sels


def main():
    ap=argparse.ArgumentParser();ap.add_argument("--record",action="store_true");ap.add_argument("--emit",type=Path)
    a=ap.parse_args();t=time.process_time()
    original=gzip.decompress((PARENT/"radius15.cnf.gz").read_bytes())
    assert hashlib.sha256(original).hexdigest()==PARENT_HASH
    header,body=original.split(b"\n",1)
    _,_,v,c=header.split();v=int(v);c=int(c)
    dbits=json.loads((PARENT/"radius15.json").read_bytes())["checked"]["D_bits"]
    net,sums,sels=suffix(v,body,dbits)
    extra=b"".join((" ".join(map(str,r))+" 0\n").encode() for r in net.rows)
    raw=f"p cnf {net.top} {c+len(net.rows)}\n".encode()+body+extra
    result=dict(variables=net.top,clauses=c+len(net.rows),new_variables=net.top-v,new_clauses=len(net.rows),
                source_sha256=PARENT_HASH,sha256=hashlib.sha256(raw).hexdigest(),raw_bytes=len(raw),column_bits=sums,
                D_bits=dbits,min_axis_selectors=sels)
    if a.emit:a.emit.write_bytes(gzip.compress(raw,mtime=0,compresslevel=6))
    f=HERE/"model.json"
    if a.record:f.write_text(json.dumps(result,indent=1)+"\n")
    else:assert result==json.loads(f.read_bytes())
    print(result["variables"],result["clauses"],result["sha256"],round(time.process_time()-t,3))
if __name__=="__main__":main()

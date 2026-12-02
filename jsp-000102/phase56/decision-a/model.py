"""Portable physical DIMACS model for direction profile A and optional phase-43 overlay."""
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
PROFILE=(88,85,85,85,85,85,85,85)
PARENT_SHA='c1541ac714dbdaaafe3826dd1028674ac30320455f17cd508401c2ed56320b1a'

def cube(n):
    edges=[(x,x^(1<<i)) for x in range(1<<n) for i in range(n) if not x>>i&1]
    lookup={p:i+1 for i,p in enumerate(edges)}; assert len(lookup)==len(edges)==n*(1<<(n-1))
    columns=[[j+1 for j,(a,b) in enumerate(edges) if a^b==1<<i] for i in range(n)]
    faces=[]
    for i,j in itertools.combinations(range(n),2):
        for x in range(1<<n):
            p,q=1<<i,1<<j
            if x&(p|q):continue
            faces.append(tuple(lookup[u,v] for u,v in [(x,x|p),(x,x|q),(x|p,x|p|q),(x|q,x|p|q)]))
    assert len(set(map(frozenset,faces)))==n*(n-1)//2*(1<<(n-2))
    return edges,columns,faces

class Counter:
    def __init__(self,top):
        self.top=top;self.gates=[];self.clauses=[]
    def gate(self,keys,carry):
        self.top+=1;out=self.top
        for mask in range(1<<len(keys)):
            bits=mask.bit_count()
            value=bits>=2 if carry else bits%2
            self.clauses.append(tuple(-v if mask>>i&1 else v for i,v in enumerate(keys))+(out if value else -out,))
        self.gates.append([keys,carry,out])
        return out
    def add(self,inputs):
        buckets=[list(inputs)]
        for bucket in buckets:
            following=[]
            while len(bucket)>1:
                group=tuple(bucket.pop() for _ in range(min(len(bucket),3)))
                bucket.append(self.gate(group,False))
                following.append(self.gate(group,True))
            if following:buckets.append(following)
        return [b[0] for b in buckets]

def pins(words,profile):
    assert len(words)==len(profile)
    return [(v if value>>i&1 else -v,) for word,value in zip(words,profile) for i,v in enumerate(word)]

def compact(n,profile):
    edges,columns,faces=cube(n)
    assert len(profile)==n and all(0<=v<=len(columns[0]) for v in profile)
    counter=Counter(len(edges));words=[counter.add(col) for col in columns]
    clauses=[tuple(-v for v in face) for face in faces]+counter.clauses+pins(words,profile)
    return counter.top,clauses,words,counter.gates

def body(rows):
    return b''.join((' '.join(map(str,row))+' 0\n').encode() for row in rows)

def dimacs(top,rows):
    return f'p cnf {top} {len(rows)}\n'.encode()+body(rows)

def overlay():
    p=HERE.parents[1]/'phase43/decision'
    original=gzip.decompress((p/'decision.cnf.gz').read_bytes())
    assert hashlib.sha256(original).hexdigest()==PARENT_SHA
    meta=json.loads((p/'model.json').read_bytes());assert meta['sha256']==PARENT_SHA
    _,rest=original.split(b'\n',1)
    fixed=pins(meta['column_bits'],PROFILE);assert len(fixed)==64
    payload=body(fixed);v=meta['variables'];c=meta['clauses']+64
    return f'p cnf {v} {c}\n'.encode()+rest+payload,v,c,payload

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--emit',type=Path)
    ap.add_argument('--phase43',action='store_true');args=ap.parse_args()
    assert sum(PROFILE)==683
    top,clauses,words,_=compact(8,PROFILE);raw=dimacs(top,clauses)
    data=dict(profile=list(PROFILE),physical_edges=1024,coordinate_squares=1792,
              variables=top,clauses=len(clauses),column_bits=words,
              compact_sha256=hashlib.sha256(raw).hexdigest(),compact_bytes=len(raw))
    if args.phase43:
        raw,v,c,suffix=overlay();data.update(parent_sha256=PARENT_SHA,overlay_variables=v,overlay_clauses=c,
                    overlay_bytes=len(raw),overlay_sha256=hashlib.sha256(raw).hexdigest(),
                    overlay_suffix_sha256=hashlib.sha256(suffix).hexdigest())
    if args.emit:
        if args.emit.suffix=='.gz':args.emit.write_bytes(gzip.compress(raw,mtime=0))
        else:args.emit.write_bytes(raw)
    if args.record:
        assert args.phase43
        (HERE/'models.json').write_text(json.dumps(data,indent=1)+'\n')
        (HERE/'type-a.cnf.gz').write_bytes(gzip.compress(dimacs(top,clauses),mtime=0,compresslevel=9))
        (HERE/'phase43-suffix.cnfpart').write_bytes(suffix)
    else:
        expected=json.loads((HERE/'models.json').read_bytes())
        assert all(expected[k]==v for k,v in data.items())
        assert dimacs(top,clauses)==gzip.decompress((HERE/'type-a.cnf.gz').read_bytes())
        if args.phase43:assert suffix==(HERE/'phase43-suffix.cnfpart').read_bytes()
    print(data['variables'],data['clauses'],data.get('overlay_sha256',data['compact_sha256']))
if __name__=='__main__':main()

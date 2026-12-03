"""Build each canonical proof orbit by a generating set and compare actual physical inputs."""
from pathlib import Path
from collections import Counter,defaultdict
import argparse, gzip, hashlib, json, time
D=Path(__file__).resolve().parent;P=D.parent/'eleven'
def ordered(row):
    W=int(row['holes']);d=row['degrees'];perm=sorted(range(6),key=lambda i:(d[i],i));out=0
    for v in range(64):
        if W>>v&1:out|=1<<sum((v>>i&1)<<k for k,i in enumerate(perm))
    return tuple(sorted(d)),out
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args();start=time.process_time()
    raw=json.loads(gzip.decompress((P/'lower.json.gz').read_bytes()))['records']
    groups=json.loads((P/'245.json').read_bytes())['checked']['rows']
    source=Counter(ordered(r) for r in raw);covered=Counter();total=0
    visited=defaultdict(set);sizes=[]
    for row in groups:
        ds=tuple(row['degrees']);assert sorted(ds)==list(ds)
        moves=[]
        for i in range(6):
            moves.append((1<<i,sum(1<<x for x in range(64) if x>>i&1==0),0))
        for i in range(5):
            if ds[i]==ds[i+1]:
                shift=1<<i
                # Swap bit pattern 01 with 10 at address positions i,i+1.
                mask=sum(1<<x for x in range(64) if x>>i&3==1)
                moves.append((shift,mask,(2**64-1)^(mask|mask<<shift)))
        first=int(row['holes'],16);queue=[first];seen={first}
        for x in queue:
            for shift,low,keep in moves:
                y=(x&keep)|((x&low)<<shift)|((x>>shift)&low)
                if y not in seen:seen.add(y);queue.append(y)
        assert seen.isdisjoint(visited[ds]);visited[ds].update(seen)
        # No minimum-word comparison is required: inclusion and disjointness suffice.
        n=0
        for w in seen:
            if (ds,w) in source:
                n+=source[ds,w];covered[ds,w]=source[ds,w]
        assert n==row['mul'] and n>0 and row['result'] is False
        sizes.append([n,len(seen)]);total+=len(seen)
    assert covered==source and len(groups)==355 and sum(covered.values())==3182
    r=dict(inputs=len(raw),canonical_proof_rows=len(groups),sorted_axis_images=total,sizes=sizes,
           input_sha256=hashlib.sha256((P/'lower.json.gz').read_bytes()).hexdigest(),proof_ledger_sha256=hashlib.sha256((P/'245.json').read_bytes()).hexdigest())
    cost=round(time.process_time()-start,3);f=D/'orbits.json'
    if args.record:f.write_text(json.dumps(dict(checked=r,cpu_seconds=cost),separators=(',',':'))+'\n')
    else:assert json.loads(f.read_bytes())['checked']==r
    print(len(groups),total,len(raw),cost)
if __name__=='__main__':main()


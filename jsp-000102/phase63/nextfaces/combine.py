"""Apply only fully certified local upper bounds to each of the 21 physical four-cell sums."""
import gzip,hashlib,json,sys
from pathlib import Path
from collections import Counter
P=Path(__file__).resolve().parent;R=P.parent/'rank2'
def data(f):return json.loads(gzip.decompress(f.read_bytes()))
def run(record,proofs):
    group=json.loads((R/'count.json').read_bytes())['checked']['classes']
    frontier=data(R/'dual-open.json.gz');book=data(P/'charts.json.gz')
    price={int(m):v for m,v in book['prices'].items()};dense=json.loads((P/'tested.json').read_bytes())['checked']['rows']
    lower=price.copy()
    for m,k,benef,orb,status,*vt in dense:
        if status=='NONE':lower[m]=min(lower[m],k-1)
    if proofs:
        other=json.loads((P/'both.json').read_bytes())['checked']['rows']
        for m,k,benef,status,*vt in other:
            if status=='NONE':lower[m]=min(lower[m],k-1)
    excluded=[];stay=[];margins=Counter()
    for row,uses in zip(frontier,book['charts'],strict=True):
        G=[uses[i:i+4] for i in range(0,84,4)]
        assert min(sum(price[m] for m in line) for line in G)>=425
        score,j=min((sum(lower[m] for m in line),j) for j,line in enumerate(G))
        margins[score]+=1
        if score<425:excluded.append([*row,j,score,G[j]])
        else:stay.append(row)
    summary=dict(rejected_orbits=len(excluded),rejected_labelled=sum(v*group[i]['spaces'] for i,_,v,*extras in excluded),
                 remaining_orbits=len(stay),remaining_labelled=sum(v*group[i]['spaces'] for i,_,v in stay),
                 price_changes=[[m,price[m],lower[m]] for m in sorted(lower) if lower[m]!=price[m]],
                 histogram=sorted(margins.items()),rows=excluded)
    summary=json.loads(json.dumps(summary));prefix='combined' if proofs else 'dense'
    buf=json.dumps(stay,separators=(',',':')).encode();summary['raw_survivor_sha256']=hashlib.sha256(buf).hexdigest()
    f=P/(prefix+'.json');z=P/(prefix+'-open.json.gz')
    if record:f.write_text(json.dumps(summary,indent=1)+'\n');z.write_bytes(gzip.compress(buf,mtime=0))
    else:assert json.loads(f.read_bytes())==summary and gzip.decompress(z.read_bytes())==buf
    print(summary['rejected_orbits'],summary['rejected_labelled'],summary['remaining_orbits'],summary['remaining_labelled'])
if __name__=='__main__':run('--record' in sys.argv,'--proofs' in sys.argv)

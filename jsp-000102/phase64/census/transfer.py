"""Transport the two classified sizes to actual four-face partitions on the v2 frontier."""
from pathlib import Path
from collections import Counter
import gzip, json, argparse

D = Path(__file__).resolve().parent
OLD = D.parents[1] / 'phase63'
def read(f):
    b=f.read_bytes()
    return json.loads(gzip.decompress(b) if f.suffix=='.gz' else b)
def inputs():
    front=read(OLD/'rank2/dual-open.json.gz')
    charts=read(OLD/'nextfaces/charts.json.gz')
    shapes={n:{w for w,*_ in read(D/f'atlas{n}.json.gz')['crossing_masks']} for n in (131,132)}
    assert shapes[132]<=shapes[131]
    old={int(w):k for w,k in charts['prices'].items()}
    for name,status_at in [('tested',4),('both',3)]:
        for row in read(OLD/f'nextfaces/{name}.json')['checked']['rows']:
            if row[status_at]=='NONE':old[row[0]]=min(old[row[0]],row[1]-1)
    price={w:min(k,130+int(w in shapes[131])+int(w in shapes[132])-32+w.bit_count()) for w,k in old.items()}
    indices={(r[0],r[1]):i for i,r in enumerate(front)}
    return indices,charts['charts'],price,old
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    indices,charts,price,old=inputs()
    front=read(OLD/'nextfaces/remaining.json.gz')
    groups=read(OLD/'rank2/count.json')['checked']['classes']
    excluded=[]; survivors=[];hist=Counter()
    for i,w,n in front:
        cells=charts[indices[i,w]]
        best,j=min((sum(price[t] for t in cells[j:j+4]),j) for j in range(0,84,4))
        hist[best]+=1
        if best<425:excluded.append([i,w,n,j//4,best,cells[j:j+4]])
        else:survivors.append([i,w,n])
    obj=dict(start=len(front),reduced_shapes=sum(price[w]<k for w,k in old.items()),hist=sorted(hist.items()),
             removed=len(excluded),labelled=sum(n*groups[i]['spaces'] for i,w,n,*_ in excluded),excluded=excluded)
    for fn,rows in [('scalar.json.gz',obj),('scalar-open.json.gz',survivors)]:
        raw=json.dumps(rows,separators=(',',':')).encode()
        if args.record:(D/fn).write_bytes(gzip.compress(raw,mtime=0))
        else:assert gzip.decompress((D/fn).read_bytes())==raw
    print({k:v for k,v in obj.items() if k!='excluded'},flush=True)
if __name__=='__main__':main()

"""Exact upper contributions for a Q4 in the fixed 302 layer and a specified far heavy mask."""
import argparse,gzip,json,resource,subprocess,tempfile,time
from pathlib import Path
from itertools import permutations,combinations
from functools import lru_cache
D=Path(__file__).resolve().parent
def ins(x,k):return (x%(1<<k))|((x>>k)<<(k+1))
def rem(x,k):return (x%(1<<k))|((x>>(k+1))<<k)
def moves():
    for axes3 in permutations(range(3)):
        axes=(*axes3,3)
        for t in range(16):
            img=[sum(((x>>i)&1)<<k for i,k in enumerate(axes))^t for x in range(16)]
            emap=[8*axes[k]+rem(img[ins(b,k)],axes[k]) for k in range(4) for b in range(8)]
            hm=[sum(1<<(img[x]%8) for x in range(8) if h>>x&1) for h in range(256)]
            yield emap,hm
@lru_cache()
def forms():return list(moves())
@lru_cache()
def normal(w):
    xs=[i for i in range(32) if w>>i&1]
    best,j=min((sum(1<<ed[i] for i in xs),j) for j,(ed,h) in enumerate(forms()))
    return best,j
def charts(g):
    result=[]
    for triple in combinations(range(6),3):
        A=(*triple,6);a=sum(1<<k for k in triple);cells=[]
        for v in range(64):
            if v&a:continue
            xs=[v+sum((x>>j&1)<<k for j,k in enumerate(A)) for x in range(16)]
            low=sum(((g[k]>>rem(xs[ins(b,j)],k))&1)<<(8*j+b) for j,k in enumerate(A) for b in range(8))
            key,m=normal(low);cells.append((sum(1<<x for x in xs[:8]),key,m))
        result.append((85+sum((43 if k<3 else 39) for k in triple),cells))
    return result
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');o=p.parse_args()
    start=time.monotonic();gs=json.loads((D/'facet302.json').read_bytes())['classes']
    charts_by_id=[charts(g[:7]) for g in gs]
    keys=sorted({k for c in charts_by_id for n,cells in c for mask,k,m in cells})
    print('fixed Q4 types',len(keys),flush=True)
    path=D/'conditional-prices.json.gz'
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'calc';subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'conditioned.cpp','-o',exe],check=True)
        raw=subprocess.check_output([exe],input=''.join(f'{w}\n' for w in keys).encode())
    rows=[list(map(int,r.split())) for r in raw.splitlines()];assert [r[0] for r in rows]==keys
    out=json.dumps(rows,separators=(',',':')).encode()
    if o.record:path.write_bytes(gzip.compress(out,mtime=0))
    else:assert gzip.decompress(path.read_bytes())==out
    ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('cpu',round(time.process_time()+ch.ru_utime+ch.ru_stime,3),'wall',round(time.monotonic()-start,3),'rss',ch.ru_maxrss,flush=True)
if __name__=='__main__':main()

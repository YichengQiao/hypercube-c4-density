"""Bound extensions of a fixed, fully labelled 300-edge near facet by pricing the remaining physical slots."""
from pathlib import Path
from itertools import combinations
from functools import cache
from collections import Counter
import argparse,gzip,json,time,os,sys
P=Path(__file__).resolve().parent;J=P.parents[1]
os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
BONDS=[(x+l,(x|1<<i)+l) for x in range(64) for i in range(6) if not x>>i&1 for l in (0,64)]
def near_faces():
    chart=json.loads(gzip.decompress((P.parent/'near248/classes.json.gz').read_bytes()))
    board=json.loads(gzip.decompress((P.parent/'near248/catalogue.json.gz').read_bytes()))['checked']['representatives']
    out=[]
    for c,w,mul in board:
        H=int(chart[c][0],16);word=int(w,16)
        ed=[e for j,e in enumerate(BONDS) if word>>j&1]+[(x,x+64) for x in range(64) if not H>>x&1]
        assert len(ed)==len(set(ed))==300
        out.append(set(ed))
    return out
CAP=[0,1,3,9,24,56,132,304]
@cache
def geometry():
    edges=[(x,x+(1<<d)) for x in range(256) for d in range(8) if not x>>d&1]
    unknown={e:j for j,e in enumerate(e for e in edges if e[1]>=128)}
    rows=[];desc=[]
    for n in range(2,8):
        for dirs in combinations(range(8),n):
            m=sum(1<<d for d in dirs)
            for sig in range(256):
                if sig&m or (not m&128 and sig<128):continue
                pts=[x for x in range(256) if x&~m==sig]
                es=[(x,x+(1<<d)) for x in pts for d in dirs if not x>>d&1]
                fixed=[e for e in es if e[1]<128];free=[unknown[e] for e in es if e[1]>=128]
                rows.append(free);desc.append((n,fixed,dirs,sig))
    for j in range(8):
        row=[idx for e,idx in unknown.items() if e[0]^e[1]==1<<j]
        fixed=[e for e in edges if e[1]<128 and e[0]^e[1]==1<<j]
        rows.append(row);desc.append((8,fixed,(j,),0))
    return rows,desc,len(unknown)
@cache
def local():
    p=json.loads(gzip.decompress((P/'prices.json.gz').read_bytes()))
    return {**{int(n):dict(rows) for n,rows in p.items()},5:dict(json.loads(gzip.decompress((P/'high.json.gz').read_bytes())))}
def bounds(M):
    from slices import section
    rows,desc,nv=geometry();b=[]
    for n,es,dirs,sig in desc:
        near=sum(e in M for e in es)
        if n==8:cap=88 if dirs[0]==6 else 85
        else:cap=CAP[n]
        if n in (4,5,6) and es and dirs[-1]==7:
            w=section(M,dirs,sig);v=local()[n-1][w]
            cap=v if n==6 else near+v
        b.append(cap-near)
    return b
def price(row,co,B,n):
    S=row['scale'];r=[S]*n;cost=0
    for j,w in row['prices']:
        assert 0<=j<len(co) and w>0
        cost+=w*B[j]
        for c in co[j]:r[c]-=w
    return (cost+sum(max(z,0) for z in r))//S
def main():
    p=argparse.ArgumentParser();p.add_argument('--solve',action='store_true');p.add_argument('--n',type=int,default=74);a=p.parse_args()
    t=time.process_time();tbl,desc,nv=geometry();file=P/f'price-{a.n}.json.gz'
    stored={} if a.solve else json.loads(gzip.decompress(file.read_bytes()))['checked']
    if a.solve:
        sys.path.insert(0,str(J/'phase9/upper/.deps'));from scipy.optimize import linprog
        from scipy.sparse import csr_matrix
        import numpy as np
        rowptr=np.cumsum([0]+list(map(len,tbl)));A=csr_matrix(([1]*rowptr[-1],[i for row in tbl for i in row],rowptr),shape=(len(tbl),nv))
    d=[]
    for i,M in enumerate(near_faces()[:a.n]):
        b=bounds(M)
        if a.solve:
            opt=linprog(-np.ones(nv),A_ub=A,b_ub=b,bounds=(0,1),method='highs')
            assert opt.success,opt.message
            S=1000000;rec=dict(scale=S,prices=[[j,round(-x*S)] for j,x in enumerate(opt.ineqlin.marginals) if round(-x*S)>0],lp=round(-opt.fun,5))
        else:rec=stored[i]
        ub=price(rec,tbl,b,nv)
        if a.solve:rec['upper']=ub
        else:assert rec['upper']==ub
        d.append(rec)
    if a.solve:file.write_bytes(gzip.compress(json.dumps(dict(checked=d,cpu=time.process_time()-t),separators=(',',':')).encode(),mtime=0))
    print('additional required 383',Counter(r['upper'] for r in d),[r['lp'] for r in d[:8]],'cpu',time.process_time()-t)
if __name__=='__main__':main()

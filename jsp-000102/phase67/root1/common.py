from pathlib import Path
import argparse,collections,gzip,hashlib,json,resource,subprocess as sp,sys,tempfile,time
HERE=Path(__file__).resolve().parent
PREV=HERE.parents[1]/'phase66'
sys.path.insert(0,str(PREV/'affine'))
from front import red,roots,L,caps,ts,cost,meter
import fast
def front():
    raw=gzip.decompress((PREV/'single/remaining.txt.gz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==json.loads((PREV/'single/front.json').read_bytes())['raw_sha256']
    rows=[(int(j),int(h,16),int(n),int(g)) for r,j,h,n,g in (l.split() for l in raw.splitlines()) if int(r)==1]
    assert len(rows)==2007 and sum(n for j,h,n,g in rows)==3988
    return rows
def commit(name,data,start,save):
    dest=HERE/(name+'.json');data=json.loads(json.dumps(data))
    if save:dest.write_text(json.dumps(dict(checked=data,cost=meter(start)),separators=(',',':'))+'\n')
    else:assert data==json.loads(dest.read_bytes())['checked']
def saturation(save):
    start=cost();rs=[r for r in front() if r[-1]==0];terms={};keys=set()
    for j,h,n,g in rs:
        terms[j]=ts(1,h,0);keys.update((w,m,0) for goal,debt,cells in terms[j] for w,m,*_ in cells)
    dd,ww=red.tables(keys);res=[]
    for j,h,n,g in rs:
        sol=red.refine(1,h,terms[j],dd)
        if sol is not None:res.append([j,hex(h),n,g,hex(sol[0]),hex(sol[1])])
    commit('saturation',dict(inputs=len(rs),remaining=res),start,save)
    print('saturated roots',len(rs),'->',len(res),meter(start),flush=True)
if __name__=='__main__':saturation('--record' in sys.argv)

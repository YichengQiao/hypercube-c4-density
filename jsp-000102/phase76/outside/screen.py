from itertools import combinations
from pathlib import Path
E={tuple(map(int,l.split())) for l in (Path(__file__).resolve().parents[2]/'phase75/plus/audit/outside.edges').read_text().splitlines()}
def active(x,j):return tuple(sorted((x,x^(1<<j))))in E
def bound(d,variable):
    edge={x:[x^(1<<j)for j in range(8)if j not in variable and active(x,j)and active(x^(1<<d),j)]for x in range(256)if not (x>>d)&1 and x.bit_count()&1}
    right={}
    def aug(x,seen):
        for y in edge[x]:
            if y in seen:continue
            seen.add(y)
            if y not in right or aug(right[y],seen):
                right[y]=x
                return True
        return False
    for x in edge:aug(x,set())
    return 128-len(right)
from collections import Counter
q=Counter((x^y).bit_length()-1 for x,y in E)
if __name__=='__main__':
    import json,time,sys
    start=time.process_time()
    jobs={}
    for j in [1,2,3,4,5]:
        v=[(sum(bound(i,ds)-q[i]for i in ds),ds) for ds in combinations(range(8),j)]
        jobs[str(j)]=[len(v),max(h for h,_ in v),[list(ds)for h,ds in v if h>=4]]
        print(j,len(v),sum(n>=4 for n,_ in v),max(v))
    receipt=Path(__file__).with_name('screen.json')
    if '--record' in sys.argv: receipt.write_bytes(json.dumps(dict(checked=jobs,cpu_s=time.process_time()-start)).encode())
    assert json.loads(receipt.read_bytes())['checked']==jobs

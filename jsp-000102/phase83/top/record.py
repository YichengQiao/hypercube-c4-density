from pilot import *
import combine
import price
def charts(t):
    rows=[r for r in groups(15)if r[0]==13 and r[1]!=6]
    assert all(r[2]<=32 for r in rows)
    combine.groups=lambda _:rows
    data=combine.combine(t,[13])
    assert all(len(w)==15 for _,w in data['words'])
    return data
def pricing(t):
    import types
    code=(M/'price.py').read_text().replace('==17','==15').replace("'17 '","'15 '")
    z=types.ModuleType('pricing')
    z.__file__=str(M/'price.py')
    exec(code,z.__dict__)
    z.build(t)
    return z
def solve(t,W):
    worker=pricing(t)
    left=list(range(len(W)));plans=[None]*len(W)
    stages=[(18,0),(20,0),(20,1),(22,0),(22,1)]+[(22,i)for i in range(100,200)]
    for width,style in stages:
        cfg=(600000,width,style,0)
        out=worker.price(t,[W[i]for i in left],cfg)
        for i,r in zip(left,out,strict=True):
            if r[-1]:
                assert len(r)==8 and r[-2:]==[0,1]and r[-4]<cfg[0]
                plans[i]=[list(cfg),r]
        left=[i for i in left if plans[i]is None]
        print(cfg,len(left),flush=True)
        if not left:break
    return plans
if __name__=='__main__':
    t=Path('/tmp/filt83');data=charts(t)
    plans=solve(t,data['words'])
    assert all(plans)
    (P/'v13.gz').write_bytes(gzip.compress(json.dumps([data,plans]).encode(),mtime=0))

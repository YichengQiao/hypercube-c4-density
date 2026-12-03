"""LP shadow prices for a common disjunction of profiles. Rechecking uses only integers."""
from lp import *
def domain():
    gs=collections.defaultdict(set)
    for k in range(37,42):
        for h,_,*v in read(D/f'near{k}.json.gz')['rows']:gs[h].add(tuple(v))
    return {h:sorted(v)for h,v in sorted(gs.items())}
def calc(u,b,duals):
    a=[100000]*192;R=0
    for j,v in duals:
        assert 0<=j<len(faces) and isinstance(v,int) and v>=0
        R+=b[j]*v
        for i in faces[j][2]:a[i]-=v
    return R,a
def keeps(u,b,profiles,p):
    R,a=calc(u,b,p)
    if R+sum(c*max(0,s) for c,s in zip(u,a))<24800000:return []
    prefix=[]
    for i in range(6):
        values=[a[j]for j in range(i*32,(i+1)*32)for _ in range(u[j])]
        v=sorted(values,reverse=True);prefix.append([0,*itertools.accumulate(v)])
    return [q for q in profiles if R+sum(row[v] for row,v in zip(prefix,q))>=24800000]
def engine2():
    sys.path.insert(0,str(J/'phase33/transfer/.solver'))
    import highspy,numpy as np
    z=highspy.Highs();z.setOptionValue('output_flag',False);z.setOptionValue('threads',1)
    for i in range(192):z.addCol(1,0,2,0,[],[])
    for _,_,e in faces:z.addRow(0,999,len(e),e,[1]*len(e))
    for i in range(6):z.addRow(0,999,32,edges(len(faces)+i),[1]*32)
    z.setMaximize();n=len(faces)+6
    ix=np.arange(192,dtype=np.int32);ix2=np.arange(n,dtype=np.int32)
    low=np.zeros(192);low2=np.full(n,-1e10)
    def fit(u,b,goal=None):
        z.changeColsBounds(192,ix,low,np.asarray(u,dtype=np.float64))
        C=b+list(goal or [64]*6)
        z.changeRowsBounds(n,ix2,low2,np.asarray(C,dtype=np.float64))
        z.run()
        return [[j,round(v*1e5)]for j,v in enumerate(z.getSolution().row_dual[:len(faces)])if v>0]
    return fit
def run():
    gs=domain();start=time.process_time();rec='--record'in sys.argv
    lo,hi=(list(map(int,sys.argv[1:3]))if len(sys.argv)>2 else [0,32269])
    path=D/f'price-{lo}-{hi}.json.gz'
    if rec:fit=engine2()
    else:ref=read(path)
    total=nn=0;out=[]
    for i,h in enumerate(list(gs)[lo:hi]):
        u,b=args(h)
        profiles=gs[h];proof=[]
        if rec:
            p=fit(u,b)
            proof.append(p)
            v=keeps(u,b,profiles,p)
            if v:
                # Address the common quota region, then reuse each price for all remaining quotas.
                q=[sum(r[j] for r in v)/len(v)for j in range(6)]
                p=fit(u,b,q)
                v0=keeps(u,b,v,p)
                if len(v0)<len(v):proof.append(p);v=v0
        else:
            proof=ref[i][1]
            v=profiles
            for p in proof:v=keeps(u,b,v,p)
        nn+=bool(v);total+=len(v)
        out.append([h,proof,[list(r)for r in v]])
        if i%3000==2999:print(i+1,nn,total,time.process_time()-start,flush=True)
    if rec:path.write_bytes(gzip.compress(json.dumps(dict(checked=out,cpu_s=time.process_time()-start),separators=(',',':')).encode(),compresslevel=4,mtime=0))
    else:assert ref==out
    print(lo,hi,nn,total,time.process_time()-start,flush=True)
if __name__=='__main__':run()

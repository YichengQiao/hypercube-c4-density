"""Search and verify an integer tree certificate for a fixed shore."""
from charge import *
import gzip,time,json
def certificate(ub,rows,P,fix):
    v=[0]*len(ub);rhs=0
    for i,w in P:
        assert type(w)==int and w>0 and 0<=i<len(rows)
        a,b=rows[i];rhs+=w*b
        for j,m in a.items():v[j]+=w*m
    lhs=sum(v[j]*fix[j] if j in fix else min(0,v[j])*k for j,k in enumerate(ub))
    assert lhs>rhs,(lhs,rhs)
def search(goal,score,limit=50):
    import highspy as hp
    ub,rows=formula(score,0)
    from project import build,discover
    pool=json.loads((D/'projections.json').read_bytes()) if goal else []
    rows.extend(build(p,goal) for p in pool)
    s=setup(ub,rows)
    s.setOptionValue('solver','simplex')
    imp=Counter()
    for i in [0,1]:
        for (u,v),sign in data(i)[1].items():
            imp[u]+=1;imp[v]+=1
    n=0;t=time.process_time();fix={}
    def visit():
        nonlocal n
        s.run();n+=1
        if n%500==0:print(n,len(fix),round(sum(b*.5**(1+i)for i,b in enumerate(fix.values())),4),round(time.process_time()-t),flush=True)
        if time.process_time()>limit:raise TimeoutError(n)
        if s.getModelStatus()==hp.HighsModelStatus.kInfeasible:
            _,valid,Y=s.getDualRay();assert valid
            for B in [1000,10**6,10**9,10**12]:
                P=[[i,w]for i,y in enumerate(Y)if (w:=round(-y*B))>0]
                try:certificate(ub,rows,P,fix)
                except AssertionError:continue
                return [P]
            raise ValueError("rounding")
        x=s.getSolution().col_value
        j=min((j for j in range(128)if j not in fix),key=lambda j:-(0.5-abs(x[j]-.5))*(1+imp[j]*1.2))
        if goal and abs(x[j]-.5)>.4999999:
            p=discover(x)
            a,b=build(p,goal)
            if sum(c*x[i]for i,c in a.items())<=b+1e-5:raise ValueError(['integral feasible',x[:128]])
            pool.append(p);rows.append((a,b))
            s.addRow(-hp.kHighsInf,b,len(a),list(a),list(a.values()))
            n-=1
            return visit()
        if abs(x[j]-.5)>.4999999:raise ValueError(['feasible',x[:128]])
        z=[j]
        for u in (0,1):
            fix[j]=u;s.changeColBounds(j,u,u);z.append(visit())
        del fix[j];s.changeColBounds(j,0,1)
        return z
    tree=visit()
    return dict(goal=goal,score=score,tree=tree,n=n,pool=pool,cpu=time.process_time()-t)
def verify(cert):
    ub,rows=formula(cert['score'],0)
    from project import build
    assert not cert.get('pool') or cert['goal']
    rows.extend(build(p,cert['goal']) for p in cert.get('pool',[]))
    def v(t,f):
        if len(t)==1:certificate(ub,rows,t[0],f);return 1
        j,a,b=t;assert 0<=j<128 and j not in f
        return 1+v(a,{**f,j:0})+v(b,{**f,j:1})
    assert v(cert['tree'],{})==cert['n']
    print(cert['score'],cert['goal'],cert['n'],cert['cpu'])
if __name__=='__main__':
    score,goal=map(int,sys.argv[1:3]);path=D/f'm{score}-{goal}.json.gz'
    if len(sys.argv)>3:
        c=search(goal,score,int(sys.argv[3]));verify(c)
        path.write_bytes(gzip.compress(json.dumps(c,separators=(',',':')).encode(),mtime=0))
    else:
        c=json.loads(gzip.decompress(path.read_bytes()))
        assert (c['score'],c['goal'])==(score,goal)
        verify(c)

"""Price the weighted extension-square inequality on a uniform physical Q4 in a rooted Q6."""
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict,Counter
import argparse,json,os,resource,time,sys
from overlap import H,J,read,ticket_info,lookup,decimal
from charts import get as adjacency
from conditional import edges

def setup():
    active=ticket_info();masks,raw=lookup(active);nr,boards=adjacency(active)
    assert not boards and nr==[n for h,n in read(H/'overlap.json')['checked']['patterns']]
    data=[];keys=set()
    E=edges(7)
    for (h,ex,a),graph,prices in zip(active,nr,raw):
        g=int(h,16);line=[]
        for q in range(14):
            i,side=divmod(q,2);hist=Counter()
            for x in range(128):
                if x>>i&1==side:hist[x]=0
            ax=[0]*7
            for k,(x,y) in enumerate(E):
                if x in hist and y in hist and (g>>k)&1:
                    hist[x]+=1;hist[y]+=1;ax[(x^y).bit_length()-1]+=1
            key=','.join(map(str,sorted(ax)+[sum(v==k for v in hist.values()) for k in range(7)]))
            mass=sum(p for n,p in zip(masks,prices) if n&(1<<q))
            line.append((key,mass));keys.add(key)
        assert sum(v for k,v in line)==3*sum(prices)
        options=[]
        for count in range(4):
            for xs in combinations(range(14),count):
                if any(not graph[x]&(1<<y) for x,y in combinations(xs,2)):continue
                ds=count-len({x//2 for x in xs});ss=count-2*ds
                options.append((ss,ds,sum(1<<x for x in xs)))
        data.append((h,ex,a,line,options))
    return data,sorted(keys)

def strata():
    return [(1,0),(2,0),(0,1),(3,0),(1,1),(4,0),(2,1)]
def trial(data,lam):
    former=read(J/'phase45/high/transfer.json')['checked']
    K=Q(read(J/'phase19/stability/final.json')['K'])
    t=Q(former['old_slope']);B=former['B'];D=former['D']
    grouped=defaultdict(list)
    for h,n,a,line,options in data:
        for ss,ds,pos in options:
            charge=K*sum(v*(2*lam[k]-(lam[k]**2 if pos>>i&1 else 0)) for i,(k,v) in enumerate(line))/4200
            grouped[ss,ds].append((n,t*a+charge,h,pos))
    values=[]
    for s,d in strata():
        parts=[]
        if s:parts.append((s,(s-1,d)))
        if d:parts.append((2*d,(s,d-1)))
        if any(tag not in grouped for _,tag in parts):continue
        slope=Q(1)
        for _ in range(25):
            sel=[(n,max(grouped[tag],key=lambda r:r[0]-slope*r[1])) for n,tag in parts]
            denom=sum(n*r[1] for n,r in sel);assert denom>0
            rat=sum(n*r[0] for n,r in sel)/denom
            if rat==slope:break
            slope=rat
        else:raise AssertionError('fractional maximum did not stabilize')
        # This final linear check also works if some individual denominators are negative.
        assert sum(n*max(r[0]-slope*r[1] for r in grouped[tag]) for n,tag in parts)==0
        values.append([s,d,slope,[[n,r[2],r[3]] for n,r in sel]])
    rho=max(x[2] for x in values)
    assert 0<rho<1
    assert all(ex<=rho*t*Q(a) for h,ex,a,_ in read(J/'phase45/high/catalog.json') if h not in {v[0] for v in data})
    d0=Q(former['unused_slope_denominator']);I0=Q(former['unused_slope_intercept'])
    core=read(J/'phase18/final/final.json')
    C=Q(core['total_C'])-Q(core['seven_C']);M=Q(core['total_M'])
    from zipfile import ZipFile
    with ZipFile(J/'phase11/latest/.cache/asymptotic-certificate.zip') as z:s=json.loads(z.read('local.json'))['slope']
    I=Q(read(J/'phase11/latest/.cache/asymptotic/delta.json')['inter'],32*2**46)
    DD=D-t*s+K*M;N=B+t*I-K*C
    ans=((1-rho)*I0+rho*N)/((1-rho)*d0+rho*DD)
    old=Q(former['upper'])
    return dict(upper=str(ans),decimal=decimal(ans),up18=-((-ans.numerator*10**18)//ans.denominator),
                rho=str(rho),gain_from_45=decimal(old-ans),decoupled_intercept=str(C),decoupled_slope=str(M),
                strata=[[s,d,str(r),w] for s,d,r,w in values])

def fit(data,keys):
    os.environ['OPENBLAS_NUM_THREADS']='1';sys.path.append(str(J/'phase9/upper/.deps'))
    import numpy as np
    from scipy.optimize import minimize
    t=Q(read(J/'phase45/high/transfer.json')['checked']['old_slope'])
    K=Q(read(J/'phase19/stability/final.json')['K']); rows=[]
    for h,n,a,line,opts in data:
        for s,d,x in opts:
            marg=np.zeros(len(keys));over=np.zeros(len(keys))
            for j,(key,mass) in enumerate(line):
                c=float(10**6*K*mass/(4200*a));idx=keys.index(key)
                marg[idx]+=2*c
                if x>>j&1:over[idx]+=c
            rows.append((marg,over,float(10**6*(t-n/a))))
    plus,minus,bias=[np.array(x) for x in zip(*rows)]
    def cons(v):return bias+plus@v[:-1]-minus@(v[:-1]**2)-v[-1]
    def deriv(v):return np.column_stack((plus-2*minus*v[:-1],-np.ones(len(rows))))
    obj=np.zeros(len(keys)+1);obj[-1]=-1
    x=minimize(lambda v:obj@v,np.r_[np.ones(len(keys))*5,0.],jac=lambda v:obj,
               constraints=dict(type='ineq',fun=cons,jac=deriv),bounds=[(0,30)]*len(keys)+[(0,100)],
               method='SLSQP',options=dict(ftol=2e-10,maxiter=300))
    return {k:Q(round(v*4096),4096) for k,v in zip(keys,x.x[:-1])}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--fit',action='store_true');args=ap.parse_args()
    st=time.process_time();wt=time.monotonic();data,keys=setup()
    if args.fit:
        l=fit(data,keys);(H/'moments-witness.json').write_text(json.dumps({k:str(w) for k,w in l.items()},indent=1)+'\n')
    else:l={k:Q(v) for k,v in read(H/'moments-witness.json').items()}
    assert sorted(l)==keys
    res=trial(data,l)
    cost=dict(cpu_s=round(time.process_time()-st+sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2]),3),wall_s=round(time.monotonic()-wt,3),
              peak_rss_kib=max(resource.getrusage(q).ru_maxrss for q in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if args.fit:(H/'moment.json').write_text(json.dumps(dict(checked=res,cost=cost),indent=1)+'\n')
    else:assert read(H/'moment.json')['checked']==res
    print(res['decimal'],res['gain_from_45'],len(keys),cost)
if __name__=='__main__':main()

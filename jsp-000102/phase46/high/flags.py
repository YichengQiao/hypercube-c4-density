"""Weight individual marked Q7--Q6 flags; pair product is bounded by the average of the two squares."""
from fractions import Fraction as Q
import argparse,json,os,resource,sys,time
from moment import H,J,read,setup,trial

def differentiated(data):
    ans=[]
    for h,n,a,line,opts in data:
        ans.append((h,n,a,[(h+'-'+str(i),mass) for i,(_,mass) in enumerate(line)],opts))
    return ans
def fit(data):
    os.environ['OPENBLAS_NUM_THREADS']='1';sys.path.append(str(J/'phase9/upper/.deps'))
    import numpy as np
    from scipy.optimize import minimize
    weights={}
    for h,ex,a,line,opts in data:
        mass=np.array([float(Q(m,sum(q for k,q in line))) for _,m in line])
        inc=np.array([[int(x>>i&1) for i in range(14)] for _,_,x in opts])*mass
        val=lambda z:2*mass@z[:-1]-inc@(z[:-1]**2)-z[-1]
        jac=lambda z:np.column_stack((2*mass-2*inc*z[:-1],-np.ones(len(opts))))
        obj=np.r_[np.zeros(14),-1.]
        result=minimize(lambda z:obj@z,np.r_[np.ones(14)*4,0.],jac=lambda z:obj,method='SLSQP',
                      bounds=[(0,60)]*14+[(0,100)],constraints=dict(type='ineq',fun=val,jac=jac),
                      options=dict(ftol=1e-12,maxiter=350))
        for (k,_),x in zip(line,result.x):weights[k]=Q(round(x*4096),4096)
    return weights

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--fit',action='store_true');args=p.parse_args()
    st=time.process_time();wt=time.monotonic();source,_=setup();data=differentiated(source)
    if args.fit:
        w=fit(data);(H/'flags-witness.json').write_text(json.dumps({k:str(v) for k,v in w.items()},indent=1)+'\n')
    else:w={k:Q(v) for k,v in read(H/'flags-witness.json').items()}
    checked=trial(data,w);old=Q(read(H/'moment.json')['checked']['upper'])
    assert Q(checked['upper'])<old
    cost=dict(cpu_s=round(time.process_time()-st+sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2]),3),wall_s=round(time.monotonic()-wt,3),peak_rss_kib=max(resource.getrusage(q).ru_maxrss for q in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if args.fit:(H/'flags.json').write_text(json.dumps(dict(checked=checked,cost=cost),indent=1)+'\n')
    else:assert read(H/'flags.json')['checked']==checked
    print(checked['decimal'],checked['gain_from_45'],cost)

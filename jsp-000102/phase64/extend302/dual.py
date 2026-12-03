"""Exact nonnegative prices for three selected seven-cube roots. Optional numerical discovery."""
from coherent import *

def verify(g,prices,proof):
    A,b=data(g,prices);scale=proof['scale'];mult=proof['eq']
    assert scale>0 and len(mult)==7
    coeff=[mult[d] for d in range(7) for _ in range(64)]+[0]*128
    numerator=sum(v*n for v,n in zip(mult,quota))
    ids=[i for i,t in proof['prices']];assert ids==sorted(set(ids))
    for i,t in proof['prices']:
        assert 0<=i<len(A) and t>0;numerator+=t*b[i]
        for j,c in A[i]:coeff[j]+=t*c
    for i,c in enumerate(coeff):numerator+=max(0,(scale if i>=448 else 0)-c)
    return numerator

def discover(L,prices):
    sys.path.insert(0,str(D.parents[1]/'phase9/upper/.deps'))
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.optimize import linprog
    rows=[]
    for j in (0,5,9):
        A,b=data(L[j],prices);ptr=[0];cols=[];vals=[]
        for line in A:
            for i,c in line:cols.append(i);vals.append(c)
            ptr.append(len(vals))
        E=np.zeros((7,576))
        for d in range(7):E[d,64*d:64*d+64]=1
        fit=linprog(np.r_[np.zeros(448),-np.ones(128)],A_ub=csr_matrix((vals,cols,ptr),shape=(len(A),576)),b_ub=b,A_eq=E,b_eq=quota,bounds=(0,1),method='highs')
        assert fit.success
        scale=1<<20;v=[max(0,round(-y*scale)) for y in fit.ineqlin.marginals]
        rec=dict(fixed=j,scale=scale,eq=[round(-y*scale) for y in fit.eqlin.marginals],prices=[[i,c] for i,c in enumerate(v) if c])
        rec['numerator']=verify(L[j],prices,rec);rec['upper_integer']=rec['numerator']//scale;rows.append(rec)
    return rows
if __name__=='__main__':
    t=time.monotonic();c=time.process_time();prices,table=quotes();L,_,_=sources();f=D/'dual.json'
    if '--record' in sys.argv:
        result=discover(L,prices);u=resource.getrusage(resource.RUSAGE_CHILDREN)
        f.write_text(json.dumps(dict(checked=result,cost=dict(cpu_seconds=round(time.process_time()-c+u.ru_utime+u.ru_stime,3),
                                 wall_seconds=round(time.monotonic()-t,3),peak_kib=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))),separators=(',',':'))+'\n')
    for p in json.loads(f.read_bytes())['checked']:
        assert verify(L[p['fixed']],prices,p)==p['numerator'] and p['upper_integer']==p['numerator']//p['scale']
        print(p['fixed'],p['numerator'],p['scale'],p['upper_integer'])

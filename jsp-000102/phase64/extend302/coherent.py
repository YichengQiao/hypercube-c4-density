"""Coherent relaxation over the 448 individual horizontal edges and 128 individual crossing sites."""
from cells import *
from fractions import Fraction
from math import ceil
ed=[(x,d) for d in range(7) for x in range(128) if not x>>d&1]
index={v:i for i,v in enumerate(ed)}
ab=[(2,1),(3,2),(4,3),(3,3),(3,4),(2,3),(1,2)]
ext=[0,1,3,9,24,56,132,304]

def data(g,prices):
    A=[];rhs=[]
    def row(items,r):
        A.append(items);rhs.append(r)
    for axes,points,edges,w in cells(g):
        for (a,b),bound in zip(ab,prices[w]):
            row([(index[x,d],a) for k,x,d in edges]+[(448+x,b) for x in points],bound)
    for k in range(1,7):
        for ax in combinations(range(7),k):
            mask=sum(1<<d for d in ax)
            pts0=[x for x in range(128) if x&~mask==0]
            for loc in range(128):
                if loc&mask:continue
                pts=[x|loc for x in pts0]
                E=[(x,d) for x in pts for d in ax if not x>>d&1];R=[(index[e],1) for e in E]
                if k>=2:row(R,ext[k])
                f=sum((x,x+(1<<d)) in g for x,d in E)
                row(R+[(448+x,1) for x in pts],ext[k+1]-f)
    return A,rhs

def rounded(x,scale):
    out=[]
    for coords,total in [(range(64*d,64*d+64),t) for d,t in enumerate(quota)]+[(range(448,576),85)]:
        values=[min(scale,max(0,x[i]*scale)) for i in coords];v=[int(a) for a in values]
        add=total*scale-sum(v)
        assert 0<=add<=len(v),(total,add)
        for i in sorted(range(len(v)),key=lambda i:values[i]-v[i],reverse=True)[:add]:v[i]+=1
        out.extend(v)
    return out

def check(g,scale,v,prices):
    A,b=data(g,prices)
    assert len(v)==576 and all(0<=x<=scale for x in v) and sum(v[448:])==scale*85
    assert [sum(v[64*d:64*d+64]) for d in range(7)]==[scale*x for x in quota]
    smallest=min(r*scale-sum(v[i]*coef for i,coef in terms) for terms,r in zip(A,b))
    assert smallest>=0
    return len(A),smallest

def quotes():
    info=json.loads((D/'cells.json').read_bytes())['checked'];keys=sorted({row[0] for row in info['maxima']})
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'weights';compile(D/'weights.cpp',exe)
        s=subprocess.check_output([exe],input=(str(len(keys))+'\n'+' '.join(map(str,keys))).encode())
    table={v[0]:v[1:] for v in (list(map(int,line.split())) for line in s.splitlines())}
    assert all(table[k][3]==3*v for k,v in info['maxima'])
    return {w:table[k] for w,(k,v) in zip(info['words'],info['maxima'])},table

def discover(prices):
    sys.path.insert(0,str(D.parents[1]/'phase9/upper/.deps'))
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.optimize import linprog
    L,_,_=sources(); output=[];scale=10**6
    for j,g in enumerate(L):
        rows,rhs=data(g,prices);ptr=[0];cols=[];vals=[]
        for r in rows:
            for idx,c in r:cols.append(idx);vals.append(c)
            ptr.append(len(vals))
        A=csr_matrix((vals,cols,ptr),shape=(len(rows),576))
        eq=np.zeros((7,576))
        for d in range(7):eq[d,64*d:64*d+64]=1
        obj=np.r_[np.zeros(448),-np.ones(128)]
        fit=linprog(obj,A_ub=A,b_ub=rhs,A_eq=eq,b_eq=quota,bounds=(0,1),method='highs')
        assert fit.success
        numerical=-fit.fun
        from scipy.sparse import hstack
        eq2=np.vstack((eq,-obj))
        # An interior feasible point, enough for checked integer rounding.
        shape=hstack((A,np.ones((A.shape[0],1))),format='csr')
        res=linprog(np.r_[np.zeros(576),-1.],A_ub=shape,b_ub=rhs,A_eq=np.c_[eq2,np.zeros(8)],b_eq=quota+[85],
                    bounds=[(0,1)]*576+[(0,None)],method='highs')
        if not res.success:output.append(dict(fixed=j,upper_float=numerical,feas=False));continue
        v=rounded(res.x,scale);count,gap=check(g,scale,v,prices)
        output.append(dict(fixed=j,upper_float=numerical,scale=scale,assignment=v,rows=count,gap_numerator=gap))
        print(j,round(numerical,5),gap,flush=True)
    return output

if __name__=='__main__':
    c=time.process_time();wall=time.monotonic();prices,table=quotes();f=D/'coherent.json'
    if '--record' in sys.argv:
        vals=discover(prices);r=resource.getrusage(resource.RUSAGE_CHILDREN)
        f.write_text(json.dumps(dict(prices=table,roots=vals,cost=dict(cpu_seconds=round(time.process_time()-c+r.ru_utime+r.ru_stime,3),
                    wall_seconds=round(time.monotonic()-wall,3),peak_kib=max(r.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))),separators=(',',':'))+'\n')
    payload=json.loads(f.read_bytes());assert {int(k):v for k,v in payload['prices'].items()}==table
    L,_,_=sources()
    for row in payload['roots']:
        if 'assignment' in row:assert check(L[row['fixed']],row['scale'],row['assignment'],prices)==(row['rows'],row['gap_numerator'])
    print('integer-feasible roots',sum('assignment' in r for r in payload['roots']))

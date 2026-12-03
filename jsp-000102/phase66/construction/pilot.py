"""Integer occupancy skeleton: the exceptional unit has only an axis and a sign here."""
import sys,time,json,argparse
from pathlib import Path
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parents[1]/'phase65/construction'))
from prices import matrix

def models():
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    role,slots,rows,old=matrix();idx={e:i for i,e in enumerate(slots)}
    A=np.zeros((len(rows)+7,len(slots)))
    for j,(z,others) in enumerate(rows):
        A[j,idx[z]]=1
        for e in others:A[j,idx[e]]=-1
    for j,e in enumerate(slots):A[len(rows)+e//64,j]=1 if role[e]==2 else -1
    c=[-int(role[e]==0) for e in slots];out=[]
    for sign in [-1,1]:
        for h in range(7):
            for d in range(7):
                rhs=[old[i]-85-3*(i==h)+sign*(i==d) for i in range(7)]
                t=time.process_time()
                r=milp(c,integrality=np.ones(len(slots)),bounds=Bounds(0,1),
                       constraints=LinearConstraint(A,[-np.inf]*len(rows)+rhs,[0]*len(rows)+rhs),
                       options={'time_limit':0.2,'threads':1})
                out.append([sign,h,d,r.status,None if r.fun is None else round(-r.fun,3),round(time.process_time()-t,3)])
        print(sign, {u:sum(row[0]==sign and row[3]==u for row in out) for u in range(3)},flush=True)
    return out

if __name__=='__main__':
    r=models(); (D/'pilot.json').write_text(json.dumps(r,separators=(',',':'))+'\n')

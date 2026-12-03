"""Exact integer evaluation of a rational dual bounding the number of promotions."""
from board import D, SQUARES, source
import argparse, json, sys
from fractions import Fraction

def matrix():
    _,_,role = source()
    slots=[i for i,r in enumerate(role) if r!=1]
    rows=[(next(i for i in q if not role[i]),sorted(i for i in q if role[i]==2))
          for q in SQUARES if sorted(role[i] for i in q)==[0,2,2,2]]
    old=[sum(role[64*d:64*d+64]) for d in range(7)]
    return role,slots,rows,old

def certify(h,scale,lam,mu,feasibility=False):
    role,slots,rows,old=matrix()
    assert len(lam)==len(rows)==109 and min(lam)>=0 and len(mu)==7
    # E*x = old-target; E has +1 on a demotion, -1 on a promotion.
    prices=[0]*448
    for (z,neighbors),weight in zip(rows,lam):
        prices[z]+=weight
        for i in neighbors: prices[i]-=weight
    result=sum(u*(old[d]-85-3*(d==h)) for d,u in enumerate(mu))
    for i in slots:
        sign=1 if role[i]==2 else -1
        result+=max(0, scale*(not feasibility and not role[i])-prices[i]-mu[i//64]*sign)
    return Fraction(result,scale)

def fit():
    import numpy as np
    from scipy.optimize import linprog
    role,slots,rows,old=matrix();where={e:i for i,e in enumerate(slots)}
    A=np.zeros((len(rows),len(slots)));E=np.zeros((7,len(slots)))
    for j,(z,other) in enumerate(rows):
        A[j,where[z]]=1
        for e in other:A[j,where[e]]=-1
    for i,e in enumerate(slots):E[e//64,i]=1 if role[e]==2 else -1
    c=[-int(not role[e]) for e in slots];out=[]
    for h in range(7):
        result=linprog(c,A,[0]*len(rows),E,[old[d]-85-3*(h==d) for d in range(7)],bounds=(0,1))
        feasibility=not result.success
        if feasibility:
            assert result.status==2
            soft_A=np.hstack([A,np.zeros((len(rows),14))])
            soft_E=np.hstack([E,np.eye(7),-np.eye(7)])
            result=linprog([0]*len(slots)+[1]*14,soft_A,[0]*len(rows),soft_E,
                 [old[d]-85-3*(h==d) for d in range(7)],bounds=[(0,1)]*len(slots)+[(0,None)]*14)
            assert result.success and result.fun>0
        scale=1<<22
        lam=[round(-a*scale) for a in result.ineqlin.marginals]
        mu=[round(-a*scale) for a in result.eqlin.marginals]
        val=certify(h,scale,lam,mu,feasibility)
        if feasibility:assert val<0
        out.append(dict(heavy=h,feasibility=feasibility,scale=scale,lambda_numerators=lam,mu_numerators=mu,upper=str(val),upper_integer=val.__floor__()))
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--fit',action='store_true');args=ap.parse_args()
    if args.fit:(D/'prices.json').write_text(json.dumps(fit(),indent=1)+'\n')
    for r in json.loads((D/'prices.json').read_text()):
        v=certify(r['heavy'],r['scale'],r['lambda_numerators'],r['mu_numerators'],r['feasibility'])
        assert str(v)==r['upper'] and v.__floor__()==r['upper_integer']
        print(r['heavy'],v,r['upper_integer'])

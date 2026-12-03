"""High-score relaxation for one fixed shore using its signed distance-two graph."""
from diag import *
from collections import Counter
def formula(score=1366,goal=683):
    # first 128 variables marks, next 128 folded charges, then diagonal discrepancies
    ub=[1]*128+[15]*128
    rows=[]
    def row(a,b):
        rows.append((a,b)) # a dot x <= b
    P=sum(1 if not(k:=set(f)&H) else -1 if len(k)==2 and not set.intersection(*map(set,k)) else 0 for f in ss)
    for r in [0,1]:
        X,U,c=data(r);Y=sorted(set(range(128))-X)
        obj={};bound=4096+4*P-3*score
        for i in range(128):
            w=4 if i in X else 3
            bound-=w*q(d[i]);obj[i]=w*(d[i]-5)
        for y in Y:
            obj[128+y]=1
            for a in [-3,-2,-1,1,2,3]:
                p={y:3*a,128+y:-1}
                p.update({x:a*sig(x,y)for x in sorted(X)if (x^y).bit_count()==1})
                row(p,a*(a+1)//2-a*(2-d[y]))
        for (u,v),g in U.items():
            i=len(ub);ub.append(1);obj[i]=g
            if g>0:
                row({u:1,v:-1,i:-1},0);row({v:1,u:-1,i:-1},0)
            else:
                row({u:-1,v:-1,i:1},0);row({v:1,u:1,i:1},2)
        row(obj,bound)
    if goal:
        k=len(ub);ids={e:k+i for i,e in enumerate(es)};ub.extend([1]*448)
        for f in ss:row({ids[e]:-1 for e in f},-1)
        for u,v in sorted(H):row({u:1,v:1,ids[u,v]:-1},1)
        row({**{i:-1 for i in range(128)},**{ids[e]:1 for e in es}},448+len(H)-goal)
    return ub,rows
def setup(ub,rows):
    import highspy as hp
    h=hp.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    h.addVars(len(ub),[0]*len(ub),ub)
    for r,b in rows:h.addRow(-hp.kHighsInf,b,len(r),list(r),list(r.values()))
    return h
def test(goal,score):
    import highspy as hp
    ub,rows=formula(score,goal);h=setup(ub,rows)
    h.run();print('LP',goal,score,h.getModelStatus(),flush=True)
    if h.getSolution().value_valid:
        h.changeColsIntegrality(128,list(range(128)),[1]*128)
        h.setOptionValue('time_limit',10.)
        h.run();print('MIP',h.getModelStatus(),h.getInfo().mip_node_count,flush=True)
        if h.getSolution().value_valid:
            m={i for i,t in enumerate(h.getSolution().col_value[:128])if t>.5}
            f={(u,v)for u,v in es if u in m and v in m}
            print(len(m),4*len(H)+2*len(m)+len(f)-2*len(f&H))
if __name__=='__main__':
    test(683,1366);test(None,1367);test(None,1366)

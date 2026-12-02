"""Reprice precisely the three remaining heavy-coordinate placements after the aligned certificates."""
from price6 import *
def run():
    name='cap18';g=read(name);old=[int(e in g) for e in E]
    start=time.monotonic();records=[]
    for a,b,h in [(2,3,5),(2,6,3),(2,6,4)]:
        ad,li=scope(g,a,b)
        caps=rhs+li+[85+3*(j==h) for j in range(8)]
        axes=[[(k,1) for k in range(1024) if D[k]==i] for i in range(8)]
        rows=base+ad+axes;bounds=[(v,v) if d in (a,b) else (0,1) for v,d in zip(old,D)]
        sol=linprog(-np.ones(1024),A_ub=vstack((M,matrix(ad+axes)),format='csr'),b_ub=caps,
                    bounds=bounds,method='highs',options={'time_limit':4})
        if not sol.success:records.append([a,b,h,None,sol.status,[]]);continue
        weights=[max(0,round(-v*L)) for v in sol.ineqlin.marginals];cost=sum(v*w for v,w in zip(caps,weights))
        column=[L]*1024
        for row,w in zip(rows,weights):
            if w:
                for e,coef in row:column[e]-=w*coef
        cost+=sum((v*z if d in (a,b) else max(v,0)) for v,z,d in zip(column,old,D))
        cert=[[k,w] for k,w in enumerate(weights) if w] if cost<683*L else []
        records.append([a,b,h,cost,round(-sol.fun,6),cert])
    out=dict(den=L,rows=records,cpu=round(time.process_time(),3),elapsed=round(time.monotonic()-start,3))
    (P/'movable.json.gz').write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
    print([r[:5] for r in records],out['cpu'])
if __name__=='__main__':run()

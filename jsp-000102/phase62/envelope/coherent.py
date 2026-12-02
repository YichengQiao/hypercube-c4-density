"""Keep one physical two-layer horizontal sum per projected edge. Test four-edit masks."""
from projection import *
from frontier import placements
from scipy.sparse import hstack,vstack
from time import process_time
AX=range(7)
SLOTS=[(x,k) for x in V for k in AX if not x>>k&1]
EX={2:3,3:9,4:24,5:56,6:132,7:304}
def matrix(fam,exceptions):
    mat,rhs,old=data(fam,4,exceptions,envelope=True)
    n=len(old)
    shapes=[]
    limits=[]
    def add(row,value):
        shapes.append(row);limits.append(value)
    def row():return np.zeros(n+448,dtype=np.int16)
    zero=set(exceptions)
    var={x:i for i,x in enumerate(T) if x not in zero}
    present={x for x in V if (r[x]<=2 or x in fam) and x not in zero}
    for t,(x,k) in enumerate(SLOTS):
        a=row();a[n+t]=1
        ends=(x,x+(1<<k))
        if any(v in present for v in ends):cap=2
        else:
            cap=1
            for v in ends:
                if v in var:a[var[v]]-=1
        add(a,cap)
    for k in AX:
        a=row()
        for t,(x,j) in enumerate(SLOTS):
            if j==k:a[n+t]=1
        add(a,85);add(-a,-85)
    for d in (2,3,4,5,6):
        for axes in combinations(AX,d):
            mask=sum(1<<j for j in axes)
            for v in V:
                if v&mask:continue
                a=row()
                for t,(x,k) in enumerate(SLOTS):
                    if k in axes and x&~mask==v:a[n+t]=1
                add(a.copy(),2*EX[d])
                # This (d+1)-cube also contains present crossing edges.
                fixed=0
                for x in V:
                    if x&~mask!=v:continue
                    if x in present:fixed+=1
                    elif x in var:a[var[x]]-=1
                add(a,EX[d+1]-(1<<d)+fixed)
    matrix=vstack([hstack([mat,csr_matrix((mat.shape[0],448))]),csr_matrix(shapes)],format="csr")
    return matrix,np.concatenate([rhs,limits]),old+[(0,2)]*448
def main():
    start=process_time();survive=0
    for i,e in enumerate(placements(False)):
        mat,rhs,bds=matrix((),e)
        lp=linprog(np.zeros(len(bds)),A_ub=mat,b_ub=rhs,bounds=bds,method="highs")
        assert lp.status in (0,2)
        survive+=lp.success
        print(i,e,lp.status,round(process_time()-start,3),flush=True)
    print("survived",survive,flush=True)
if __name__=="__main__":main()

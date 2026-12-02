"""Exact rooted-square Gram transfer through the five unrooted square types."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile
import argparse
import json
import time

HERE = Path(__file__).resolve().parent
JSP = HERE.parents[1]
TYPES = (0, 1, 3, 4, 5, 6, 7, 12, 13)
UNIT = 2**56


def read(path):
    return json.loads(path.read_bytes())


def charts():
    # Vertices are bit pairs. The four edge slots are grouped by direction.
    edges = [(0,1), (2,3), (0,2), (1,3)]
    by_type = {}
    for mask in range(15):
        e = {pair for i,pair in enumerate(edges) if mask >> i & 1}
        def bit(x, d):
            return int(tuple(sorted((x,x^d))) in e)
        hist = [0]*9
        arms = 0
        for x in range(4):
            words = [bit(x,i)+2*bit(x,j)+4*bit(x^j,i)+8*bit(x^i,j) for i,j in ((1,2),(2,1))]
            hist[TYPES.index(min(words))] += 1
            arms += bit(x,1)*bit(x,2)
        by_type[len(e),arms] = tuple(F(v,4) for v in hist)
    assert len(by_type)==5
    return [(F(k,4),F(h,4),v) for (k,h),v in sorted(by_type.items())]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def solve(matrix, rhs):
    a = [[*row, t] for row,t in zip(matrix,rhs,strict=True)]
    for j in range(len(a)):
        i = next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None:
            return None
        a[i],a[j] = a[j],a[i]
        a[j] = [F(v,a[j][j]) for v in a[j]]
        for i in range(len(a)):
            if i!=j and a[i][j]:
                a[i] = [v-a[i][j]*w for v,w in zip(a[i],a[j],strict=True)]
    return [row[-1] for row in a]


def tangent(densities,arm_prob,Q,target,with_arms,equality=False):
    # On a face of the probability simplex the gradient is affine in the
    # constraints. The final inequalities verify sufficiency on all vertices.
    for impose in ([True] if equality else [False,True] if with_arms else [False]):
        rows = [[F(1)]*5, densities] + ([arm_prob] if impose else [])
        rhs = [F(1),target] + ([target**2] if impose else [])
        for k in range(len(rows),6):
            for ids in combinations(range(5),k):
                matrix = [[2*Q[i][j] for j in ids]+[-r[i] for r in rows] for i in ids]
                matrix += [[r[j] for j in ids]+[0]*len(rows) for r in rows]
                result = solve(matrix,[0]*k+rhs)
                if result is None or min(result[:k])<0:
                    continue
                q = [F(0)]*5
                for i,w in zip(ids,result[:k],strict=True):
                    q[i] = w
                if with_arms and dot(q,arm_prob)<target**2:
                    continue
                alpha,beta,*extra = result[k:]
                gamma = extra[0] if impose else F(0)
                g = [2*dot(q,row) for row in Q]
                if (not equality and gamma<0) or any(v<alpha+beta*d+gamma*h for v,d,h in zip(g,densities,arm_prob,strict=True)):
                    continue
                value = dot(q,g)/2
                return q, alpha-value-gamma*target**2,beta+2*target*gamma,gamma,value
    raise ArithmeticError("no certified supporting face")


def constants():
    with ZipFile(JSP/"phase11/latest/.cache/asymptotic-certificate.zip") as z:
        local=json.loads(z.read("local.json"))
        B=int(json.loads(z.read("transfer.json"))["floor_used"])
    assert B==local["T"]
    D=1680*2**46
    t=F(read(JSP/"phase11/frontier8/round-five.json")["slope"])
    I=read(JSP/"phase11/latest/.cache/asymptotic/delta.json")["inter"]
    info=read(JSP/"phase12/faceprice/lp-joint.json")
    return B+t*F(I,32*2**46), D-t*local["slope"], D*F(info["volume"])/F(info["norm"])


def dec(x):
    with localcontext() as ctx:
        ctx.prec=43
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def run():
    forms=read(JSP/"phase13/structure/joint.json")["vertex"]
    density,arms,types=map(list,zip(*charts(),strict=True))
    Q=[[sum(w*dot(a,z)*dot(b,z) for w,z in forms) for a in types] for b in types]
    old=read(JSP/"phase13/edge/degree.json")
    anchor=F(590882363807,10**12)
    X,J,K=constants()
    den=J+32*K*F(old["slope"])
    num=X-K*F(old["intercept"])
    assert den>0 and num/den==F(old["upper"])
    out={}
    for arms_flag in (False,True):
        q,c,m,g,value=tangent(density,arms,Q,anchor,arms_flag)
        C=48*UNIT*c
        M=48*UNIT*m
        assert den+K*M>0
        u=(num-K*C)/(den+K*M)
        out["with_degree" if arms_flag else "square_only"]=dict(probabilities=list(map(str,q)),
            intercept=str(c),slope=str(m),arm_multiplier=str(g),value_at_anchor=str(value),
            upper=str(u),decimal=dec(u),improvement=dec(num/den-u))
    return dict(classes=[[str(d),str(a),list(map(str,v))] for d,a,v in charts()],
                anchor=str(anchor),old=str(num/den),**out)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--save",action="store_true");a=p.parse_args()
    t=time.process_time();r=run();f=HERE/"square.json"
    if a.save:
        f.write_text(json.dumps(r,indent=2)+"\n")
    else:
        assert read(f)==r
    print(r["with_degree"],"CPU",round(time.process_time()-t,4))

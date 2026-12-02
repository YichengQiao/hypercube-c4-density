"""Share the square's two-arm moment with the vertex degree polynomial."""
from math import comb
import argparse
import json
import time
from square import F, HERE, JSP, UNIT, charts, constants, dec, dot, read, tangent


def evalpoly(f,x):
    return sum(k*x**i for i,k in enumerate(f))


def support(coeff,t):
    # Compute the Taylor quotient at the rational tangent point.
    val=evalpoly(coeff,t)
    slope=evalpoly([i*k for i,k in enumerate(coeff) if i],t)
    r0=coeff[2]+2*t*coeff[3]+3*t*t*coeff[4]
    r1=coeff[3]+2*t*coeff[4]
    r2=coeff[4]
    residual=[r0*t*t,-2*t*r0+r1*t*t,r0-2*t*r1+r2*t*t,r1-2*t*r2,r2]
    assert residual==[coeff[0]-val+t*slope,coeff[1]-slope,*coeff[2:]]
    candidates=[F(0),F(1)]
    if r2>0 and 0< -r1/(2*r2)<1:
        candidates.append(-r1/(2*r2))
    minimum=min(evalpoly([r0,r1,r2],x) for x in candidates)
    assert minimum>0
    return val-t*slope,slope,minimum


def run():
    density,h,types=map(list,zip(*charts(),strict=True))
    forms=read(JSP/"phase13/structure/joint.json")["vertex"]
    Q=[[sum(w*dot(a,z)*dot(b,z) for w,z in forms) for a in types] for b in types]
    old=read(JSP/"phase13/edge/degree.json")
    weight=read(JSP/"phase13/edge/degree-witness.json")
    coeff=list(map(int,weight["c"]))
    poly=[sum(coeff[j]*comb(4,j)*comb(4-j,k-j)*(-1)**(k-j) for j in range(k+1)) for k in range(5)]
    t=F(590882363807,10**12)
    q,c,m,g,value=tangent(density,h,Q,t,True,equality=True)
    # Undo the substitution h >= 2tp - t^2 made by the generic routine.
    c+=g*t*t
    m-=2*g*t
    poly[2]+=3*UNIT*g
    a,b,curvature=support(poly,t)
    baseC=F(old["intercept"])-16*F(old["beta"])
    baseL=F(old["slope"])-F(int(weight["s"]),2)
    C=baseC+16*a+48*UNIT*c
    M=32*baseL+16*b+48*UNIT*m
    X,J,K=constants()
    assert J+K*M>0
    u=(X-K*C)/(J+K*M)
    assert F(1,2)<u<F(read(HERE/"square.json")["square_only"]["upper"])
    return dict(upper=str(u),decimal=dec(u),improvement=dec(F(old["upper"])-u),anchor=str(t),
                local_degree_min_curvature=str(curvature),probabilities=list(map(str,q)),
                gram_intercept=str(c),gram_density=str(m),gram_double_arm=str(g),
                payoff_intercept=str(C),payoff_density=str(M),vertex_intercept=str(a),
                vertex_slope=str(b),gram_value_at_anchor=str(value),
                quartic=list(map(str,poly)),X=str(X),J=str(J),K=str(K))


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--save",action="store_true");a=p.parse_args()
    t=time.process_time();r=run();f=HERE/"coupled.json"
    if a.save:f.write_text(json.dumps(r,indent=2)+"\n")
    else:assert read(f)==r
    print(r["decimal"],r["improvement"],"CPU",round(time.process_time()-t,4))

from common import *
import diagram as dg,proof
from pysat.card import CardEnc,EncType,ITotalizer
BASE=dg.formula
def enhanced(h,tol):
    nv,cs=BASE(h,tol)
    for _,gap,terms in ts(1,h,tol):
        scores=[]
        for w,m,p,mp in terms:
            missing=40-caps[w][m]
            with ITotalizer(lits=[-1-x for x in mp],ubound=missing+gap,top_id=nv) as z:
                nv=z.top_id;cs.extend(z.cnf.clauses);scores+=z.rhs[missing:missing+gap+1]
        z=CardEnc.atmost(scores,gap,top_id=nv,encoding=EncType.seqcounter);nv=max(nv,z.nv);cs+=z.clauses
    return nv,cs
def main():
    p=argparse.ArgumentParser();p.add_argument('lo',type=int);p.add_argument('hi',type=int);p.add_argument('tol',type=int);p.add_argument('budget',type=int);p.add_argument('--record',action='store_true');a=p.parse_args()
    dg.formula=enhanced;proof.batch(4,a.lo,a.hi,a.tol,a.budget,a.record)
if __name__=='__main__':main()

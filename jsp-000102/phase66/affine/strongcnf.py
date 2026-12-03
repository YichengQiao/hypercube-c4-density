from front import *
from pysat.card import CardEnc,EncType,ITotalizer

def stronger_tables(root,rs,tol):
    wanted={(w,m,0) for hs,*_ in rs for _,gap,terms in ts(root,int(hs,16),tol%20) for w,m,p,mp in terms}
    return red.tables(wanted)

def stronger_formula(root,row,dic,wordmap,tol):
    """All local optimality bits can take their physical values; no assignments for
    genuinely nonoptimal cells are constrained beyond the number of lost edges."""
    h=int(row[0],16); top,cs=red.primary.formula(root,h,roots[root],(0,0),[],{},red.primary.layout(roots[root]))
    with_card=tol>=20
    for _,gap,terms in ts(root,h,tol%20):
        costs=[]
        deficits=[]
        for w,m,p,mp in terms:
            words=wordmap[w,m];top+=1;bad=top;deficits.append(bad)
            f1=dic[w,m].one;f0=dic[w,m].zero
            for a in range(40):
                if (f1|f0)>>a&1:cs.append([bad,(mp[a]+1)*(1 if f1>>a&1 else -1)])
            if with_card:
                base=40-caps[w][m]
                with ITotalizer(lits=[-(k+1) for k in mp],ubound=base+gap,top_id=top) as t:
                    top=t.top_id;cs.extend(t.cnf.clauses);costs.extend(t.rhs[base:base+gap+1])
                    if base<len(t.rhs):cs.append([-t.rhs[base],bad])
            if len(words)<=32:
                signs=[]
                for v in words:
                    top+=1;signs.append(top)
                    for a in range(40):
                        if not (f1|f0)>>a&1:cs.append([-top,(mp[a]+1)*(1 if v>>a&1 else -1)])
                cs.append([bad,*signs])
        if costs:
            t=CardEnc.atmost(costs,gap,top_id=top,encoding=EncType.seqcounter)
            cs.extend(t.clauses);top=max(top,t.nv)
        if gap<len(deficits):
            c=CardEnc.atmost(deficits,gap,top_id=top,encoding=EncType.seqcounter)
            cs.extend(c.clauses);top=max(top,c.nv)
    return top,cs

"""Necessary rows at D=57 and assumed distance >=19."""
from pathlib import Path
import sys,json,subprocess as sp,gzip,resource,tempfile,time
from collections import Counter
D=Path(__file__).resolve().parent
J=D.parents[1];R=J/'phase82/radius';M=R.parent/'mid'
sys.path.insert(0,str(R))
import bounds
from rows import feasible
def groups(t):
    def upper(q):
        return {28:10,30:11}.get(q,bounds.cost(7,q))
    ans=[]
    for v in (1,3,5,7,9,11,13):
        for a in range(0,(57-v)//2+1,2):
            b=57-v-a
            if b-a>6*v:continue
            u,w=upper(a),upper(b)
            if u is None or w is None:continue
            for k in range((a+5)//6,u+1):
                if 6*k-a>k*(k-1):continue
                for l in range((b+5)//6,min(w,k+v)+1):
                    if abs(l-k)>v or 2*min(k,l)+v<t or 6*l-b>l*(l-1):continue
                    if a==b and k>l:continue
                    for s in range(65):
                        if k+l+s<t or not (k+l+s)%2:continue
                        lb=7*s-2*sum(i.bit_count() for i in range(s))
                        U=min(7*s,k+l+v)
                        L=[r for r in range(lb,U+1,2) if feasible(v,k,l,s,r,t)]
                        if L:ans.append([v,a,b,k,l,s,L])
    return ans
def banks(rows):
    return sorted({(r[j],r[j+2])for r in rows for j in (1,2)})
if __name__=='__main__':
    for t in (25,23,21,19):
        rows=groups(t)
        print(t,len(rows),Counter(x[0]for x in rows),max([r[5]for r in rows]+[0]))
        print(banks(rows))

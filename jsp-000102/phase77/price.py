"""Fixed lower shore and crossings. Prices from LP, optional integer lower bound."""
from pathlib import Path
from collections import Counter
import sys
D=Path(__file__).resolve().parent
es=[(x,x+d) for x in range(128)for d in (1,2,4,8,16,32,64)if not x&d]
ss=[[(u,v),(u,w),(v,v+w-u),(w,v+w-u)]for u,v in es for a in range(7) if (w:=u^(1<<a))>v]
assert len(es)==448 and len(ss)==672
def decode(hex):
    b=bytes.fromhex(hex)
    assert len(b)==128
    T={x for x in range(128)if b[x]&128}
    H={(u,v)for u,v in es if b[u]&(u^v)}
    assert H=={(u,v)for u,v in es if b[v]&(u^v)}
    assert all(not set(f)<=H for f in ss)
    tt={(u,v)for u,v in es if u in T and v in T}
    return H,T,tt,4*len(H)+2*len(T)+len(tt)-2*len(tt&H)
def solve(hex,mip=0):
    import highspy as hp
    H,T,tt,z=decode(hex)
    pos=[e for e in es if e not in H&tt]
    k={e:i for i,e in enumerate(pos)}
    faces={i:[k[e]for e in s]for i,s in enumerate(ss)if all(e in k for e in s)}
    n=len(k);base=n+len(H)+len(T)
    s=hp.Highs();s.setOptionValue('output_flag',False);s.setOptionValue('threads',1)
    s.addVars(n,[0.]*n,[1.]*n);s.changeColsCost(n,list(range(n)),[1]*n)
    for v in faces.values():s.addRow(1,hp.kHighsInf,4,v,[1]*4)
    s.run();v=s.getSolution();B=100000
    P={i:round(w*B)for i,w in zip(faces,v.row_dual)if round(w*B)>0}
    load=Counter()
    for i,w in P.items():
        for a in faces[i]:load[a]+=w
    L=sum(P.values())-sum(max(0,w-B)for w in load.values())
    up=base-(L+B-1)//B
    upper={pos[i] for i,w in enumerate(v.col_value)if w<1e-6}
    if mip and base-n+len(upper)<up:
        s.changeColsIntegrality(n,list(range(n)),[1]*n)
        s.setOptionValue('time_limit',mip);s.run()
        if s.getSolution().value_valid:
            upper={pos[i] for i,w in enumerate(s.getSolution().col_value)if w<.5}
    assert all(not set(f)<=upper for f in ss)
    G=sorted(H|{(u+128,v+128)for u,v in upper}|{(u,u+128)for u in T})
    return dict(score=z,m=len(H),t=len(T),tt=len(tt),tt_selected=len(tt&H),lo=len(G),up=up),P,G
if __name__=='__main__':
    b=(D/'both.txt').read_text().split()[-1]
    r,p,g=solve(b,2)
    print(r)

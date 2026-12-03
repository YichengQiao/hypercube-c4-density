"""Pointwise signed exception certificates using physical square rows and common matchings."""
from exceptions import D,role,slots,wh,old,rhs
from board import ED,SQUARES
import json,time,sys,argparse
from collections import Counter
base=[j for j,q in enumerate(SQUARES) if sorted(role[e] for e in q)==[0,2,2,2]]
def common_match(extra,removed,offset=0):
    adj={x:[] for x in range(128) if x.bit_count()%2==0}
    for e,(x,y) in enumerate(ED):
        if e!=extra and (e in removed or role[e]!=2):continue
        if y in adj:x,y=y,x
        adj[x].append((e,y))
    out={}
    def augment(x,seen):
        for e,y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in out or augment(out[y][1],seen):out[y]=(e,x);return True
        return False
    left=sorted(adj)
    for x in left[offset:]+left[:offset]:augment(x,set())
    return sorted(e for e,x in out.values())
def validate_match(m,e):
    vertices=[v for i in m for v in ED[i]]
    assert len(m)==44 and len(set(vertices))==88 and all(j==e or role[j]==2 for j in m)
def rows_for(e,matches,lower=0):
    src=base+[j for j,q in enumerate(SQUARES) if e in q and j not in base]
    rows=[];bounds=[]
    for j in src:
        q=SQUARES[j]
        rows.append([(wh[x],1 if role[x]==0 else -1) for x in q if role[x]!=1])
        bounds.append(6-sum(role[x] for x in q)-int(e in q))
    if lower:
        rows.append([(wh[x],-1) for x in slots if role[x]==0]);bounds.append(-lower)
    for m in matches:
        validate_match(m,e)
        rows.append([(wh[x],-1) for x in m if x!=e]);bounds.append(-1)
    return rows,bounds
def leaf_bound(h,e,rows,right,leaf,pin):
    lam,mu=leaf;assert len(mu)==7 and all(0<=r<len(rows) and a>0 for r,a in lam)
    co=[-mu[x//64]*(1 if role[x]==2 else -1) for x in slots]
    result=sum(a*b for a,b in zip(mu,rhs(1,h,e//64)))
    for j,a in lam:
        result+=a*right[j]
        for k,t in rows[j]:co[k]-=a*t
    return result+sum(co[i]*pin[i] if i in pin else max(0,co[i]) for i in range(len(slots)))
def verify(z):
    n=0
    for h,e,matches,tree in z['closed']:
        assert role[e]!=2; rows,rr=rows_for(e,matches,z.get('lower',0))
        def rec(node,pin):
            nonlocal n
            if isinstance(node,dict):
                assert leaf_bound(h,e,rows,rr,node['v'],pin)<0;n+=1;return
            i,a,b=node;assert i in range(len(slots)) and i not in pin
            rec(a,{**pin,i:0});rec(b,{**pin,i:1})
        rec(tree,{wh[e]:1} if role[e]==0 else {})
    assert len({(h,e) for h,e,*_ in z['closed']})==len(z['closed'])
    return n
def fit(budget,second):
    import numpy as np
    from scipy.optimize import linprog,linear_sum_assignment
    from scipy.sparse import csr_matrix,hstack,eye,vstack
    old_z=json.loads((D/'exception.json').read_text());pairs=[(h,d) for s,h,d,_ in old_z['open'] if s==1]
    n=len(slots);E=np.zeros((7,n))
    for i,e in enumerate(slots):E[e//64,i]=1 if role[e]==2 else -1
    todo=sorted([(h,e) for h,d in pairs for e in range(64*d,64*d+64) if role[e]!=2],
                key=lambda p:(p[0]!=4,len([q for q in SQUARES if p[1] in q]),-p[1]))
    lower=5 if second else 0
    if second:todo=json.loads((D/'pinned.json').read_text())['remaining']
    # Try every physical slot once before the bounded small-tree pass.
    closed=[];remaining=todo;started=time.process_time()
    for limit in [1,9,63,255]:
      nxt=[]
      for h,e in remaining:
        if time.process_time()-started>budget:nxt.append((h,e));continue
        matches=[common_match(e,set(),o)[:44] for o in (0,19,37)]
        matches=list(map(list,dict.fromkeys(map(tuple,matches))))
        if any(len(m)!=44 for m in matches):raise AssertionError
        costs=np.full((84,84),1000.0);costs[:64,64:]=0;costs[64:,:64]=0
        field={}
        for q,(x,y) in enumerate(ED):
            if q!=e and role[q]!=2:continue
            if x.bit_count()%2:x,y=y,x
            field[x&63,y&63]=q
        pairs=list(field);rx=[i for i,j in pairs];ry=[j for i,j in pairs]
        nc=0
        def make_matrix():
            rows,right=rows_for(e,matches,lower);m=len(rows)
            A=np.zeros((m,n))
            for j,row in enumerate(rows):
                for i,c in row:A[j,i]=c
            SA=hstack([csr_matrix(A),csr_matrix((m,14)),-eye(m)],format='csr')
            SE=hstack([csr_matrix(E),eye(7),-eye(7),csr_matrix((7,m))],format='csr')
            return rows,right,SA,SE,[0]*n+[1]*(14+m)
        rows,right,AA,EE,c=make_matrix()
        def rec(pin):
            nonlocal nc,rows,right,AA,EE,c
            while True:
                if nc>=limit:raise TimeoutError
                nc+=1
                r=linprog(c,AA,right,EE,rhs(1,h,e//64),bounds=[(pin[i],pin[i]) if i in pin else (0,1) for i in range(n)]+[(0,None)]*(len(rows)+14))
                assert r.success
                if r.fun>1e-6:
                    scale=1<<18;lam=[int(round(-v*scale)) for v in r.ineqlin.marginals]
                    u=[int(round(-v*scale)) for v in r.eqlin.marginals]
                    leaf=[[(j,a) for j,a in enumerate(lam) if a],u]
                    assert leaf_bound(h,e,rows,right,leaf,pin)<0
                    return dict(v=leaf)
                if second:
                    costs[rx,ry]=[r.x[wh[q]] if q!=e else 0 for q in field.values()]
                    xx,yy=linear_sum_assignment(costs)
                    if costs[xx,yy].sum()<1-1e-7:
                        mat=sorted(field[x,y] for x,y in zip(xx,yy) if x<64 and y<64)
                        assert len(mat)==44 and mat not in matches
                        matches.append(mat);rows,right,AA,EE,c=make_matrix();continue
                choices=[(min(v,1-v),role[q]==0,i) for i,(v,q) in enumerate(zip(r.x,slots)) if 1e-7<v<1-1e-7]
                if choices:break
                removed={q for v,q in zip(r.x,slots) if v>.5 and role[q]==2}
                mat=common_match(e,removed)
                if len(mat)<44:raise ValueError('physical-occupancy')
                matches.append(mat[:44]);rows,right,AA,EE,c=make_matrix()
            i=max(choices)[2]
            return [i,rec({**pin,i:0}),rec({**pin,i:1})]
        try:tree=rec({wh[e]:1} if role[e]==0 else {});closed.append([h,e,matches,tree])
        except (TimeoutError,ValueError):nxt.append((h,e))
      remaining=nxt
      print(limit,'closed',len(closed),'left',len(remaining),'cpu',round(time.process_time()-started,2),flush=True)
    return dict(closed=closed,remaining=remaining,lower=lower,cpu=time.process_time()-started)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--fit',type=float);ap.add_argument('--second',action='store_true');a=ap.parse_args();path=D/('pinned2.json' if a.second else 'pinned.json')
    if a.fit:
        out=fit(a.fit,a.second);verify(out);path.write_text(json.dumps(out,separators=(',',':'))+'\n')
    out=json.loads(path.read_text());print('checked',len(out['closed']),'leaves',verify(out),'remaining',len(out['remaining']))

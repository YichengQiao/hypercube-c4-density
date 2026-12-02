"""Enumerate legal side allocations of single light-edge stacks after projecting along the heavy axis."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip,json,resource,time
from find import records
from pair import act,word

P=Path(__file__).resolve().parent
proj_edges=[(x,x^(1<<d)) for x in range(64) for d in range(6) if not x>>d&1]
idx={e:i for i,e in enumerate(proj_edges)}
squares=[]
for x in range(64):
    for d,j in combinations((1<<i for i in range(6) if not x>>i&1),2):
        squares.append([idx[x,x+d],idx[x,x+j],idx[x+d,x+d+j],idx[x+j,x+d+j]])

def problem(G):
    st=[int(e in G)+2*int((e[0]+64,e[1]+64) in G) for e in proj_edges]
    singles=[i for i,v in enumerate(st) if v in (1,2)]
    eq={i:i for i in singles}
    def rep(i):
        while eq[i]!=i:eq[i]=eq[eq[i]];i=eq[i]
        return i
    constraints=[]
    for sq in squares:
        if 0 in [st[t] for t in sq]:continue
        one=[t for t in sq if st[t] in (1,2)]
        assert {st[i] for i in one}=={1,2}
        if len(one)==2:eq[rep(one[0])]=rep(one[1])
        else:constraints.append(one)
    gids=sorted({rep(i) for i in singles})
    grp={u:j for j,u in enumerate(gids)}
    gs={q:grp[rep(q)] for q in singles}
    groups=[[q for q in singles if gs[q]==i] for i in range(len(gids))]
    # Equality components use flip bits relative to the supplied assignment.
    neq=[]
    for c in constraints:
        signs={(gs[q],st[q]-1) for q in c}
        if any((j,1-z) in signs for j,z in signs):continue
        neq.append(sorted(signs))
    return st,groups,neq

def assignments(grps,neq,cap):
    # Each NAE condition is a positive-side clause and its complement.
    clauses=[]
    for clause in neq:
        for target in (0,1):
            good=bad=0
            for v,s in clause:
                if s==target:bad|=1<<v
                else:good|=1<<v
            clauses.append((good,bad))
    n=len(grps);full=(1<<n)-1
    degree=[sum((a|b)>>j&1 for a,b in clauses) for j in range(n)]
    order=sorted(range(n),key=lambda j:(-degree[j],j))
    out=[]
    def dfs(pos,neg):
        if len(out)>cap:return
        while True:
            pp=pos;nn=neg
            for a,b in clauses:
                if a&pos or b&neg:continue
                fresh=(a|b)&~(pos|neg)
                if not fresh:return
                if fresh&(fresh-1):continue
                if fresh&a:pp|=fresh
                else:nn|=fresh
            if pp&nn:return
            if pp==pos and nn==neg:break
            pos,neg=pp,nn
        if pos|neg==full:out.append(pos);return
        bit=1<<next(j for j in order if not (pos|neg)>>j&1)
        dfs(pos,neg|bit);dfs(pos|bit,neg)
    # Fix one flip to zero. Complementing every flip swaps heavy sides.
    dfs(0,1 if n else 0)
    return out

def changed(G,st,groups,flip):
    T=set(G)
    for i,J in enumerate(groups):
        if not (flip>>i)&1:continue
        for k in J:
            x,y=proj_edges[k]
            T.symmetric_difference_update([(x,y),(x+64,y+64)])
    return T

def read():
    raw=list(records((P/'spins.txt').read_bytes()))
    classes=[];prs=[]
    for ln in gzip.decompress((P/'pair-rows.txt.gz').read_bytes()).splitlines():
        f=ln.split()
        if f[0]==b'C':
            e,k,t,*p=map(int,f[1:]);classes.append(act(raw[k],t,p))
        if f[0]==b'P':prs.append(list(map(int,f[1:])))
    return classes,prs

if __name__=='__main__':
    classes,prs=read()
    use=sorted(set(i for i,j,m,*_ in prs if m==52)|set(j for i,j,m,*_ in prs if m==52))
    c=Counter()
    for i in use:
        st,g,co=problem(classes[i]);o=assignments(g,co,8192)
        c[len(o)]+=1
    print(len(use),c,time.process_time())

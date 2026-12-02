"""Actual sparse-edge score on the reduced row-8 data, with a width-only planning mode."""
import argparse
import hashlib
from collections import defaultdict
from itertools import combinations
import json
import time
from pilot import HERE, T, F, possible_full, even, p

def factors(conf):
    rows=[]
    penalty=len(possible_full)+1
    def add(kind,index,scope,fn):
        scope=tuple(sorted(scope))
        values=[]
        for w in range(1<<len(scope)):
            a={e for j,e in enumerate(scope) if (w>>j)&1}
            values.append(fn(a))
        rows.append((scope,values,kind,index))
    for e in sorted(T):
        add('role',e,{e},lambda a: 0 if a else -3)
    for i in possible_full:
        s=set(F[i])-T
        add('full',i,s,lambda a:int(a==s))
    for i in conf['opposite']:
        x,y,z,w=F[i]
        s=set(F[i])
        add('opposite',i,s-T,lambda a:-int(s&(a|T) in ({x,w},{y,z})))
    for i in conf['c4']:
        add('c4',i,F[i],lambda a:-penalty*int(len(a)==4))
    for i in conf['parity']:
        add('parity',i,F[i],lambda a:-penalty*int(len(a)%2!=int(i not in even)))
    for kind in ('high','low'):
        for v in conf[kind]:
            s=set(p.star(v))
            def fn(a):
                d=len(s&(T|a))
                h=max(0,d-6) if kind=='high' else max(0,5-d)
                return -(h*(h+1)//2)
            add(kind,v,s-T,fn)
    return rows

def plan(rows):
    nbs=defaultdict(set)
    for s,*_ in rows:
        for x in s:nbs[x].update(set(s)-{x})
    bags=[]
    while nbs:
        x=min(nbs,key=lambda x:(sum(b not in nbs[a] for a,b in combinations(nbs[x],2)),len(nbs[x]),x))
        ns=nbs.pop(x)
        bags.append((x,len(ns)))
        for a in ns:nbs[a]=(nbs[a]|ns)-{a,x}
    return bags

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--solve',action='store_true');ap.add_argument('--record',action='store_true')
    args=ap.parse_args();start=time.process_time()
    rows=factors(json.loads((HERE/'min8.json').read_bytes())['settings'])
    bags=plan(rows)
    stat=dict(factors=len(rows),variables=len(bags),width=max(w for x,w in bags),
              extensions=sum(2**(w+1) for x,w in bags),penalty=len(possible_full)+1)
    if args.solve:
        from factors import optimize
        steps,final=optimize(rows,capture=True)
        pool={i:(s,t) for i,(s,t,*_) in enumerate(rows)}
        for whole,used,scope,t,uid in steps:pool[uid]=(scope,t)
        def value(i,g):
            scope,t=pool[i]
            return t[sum(int(e in g)<<j for j,e in enumerate(scope))]
        stat['maximum']=sum(value(k,set()) for k in final);assert stat['maximum']==0
        # Recover an attaining physical assignment, then check it directly.
        chosen=set()
        for whole,used,scope,t,uid in reversed(steps):
            x=whole[0]
            if sum(value(i,chosen) for i in used)!=value(uid,chosen):
                chosen.add(x)
                assert sum(value(i,chosen) for i in used)==value(uid,chosen)
        counts=defaultdict(int)
        for i,(s,t,tag,idx) in enumerate(rows):counts[tag]+=value(i,chosen)
        assert sum(counts.values())==0 and all(e in p.edges for e in chosen)
        stat['attaining_local_edges']=sorted(chosen);stat['attaining_scores']=dict(counts)
        stat['table_sha256']=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()
        stat['intermediate_sha256']=hashlib.sha256(json.dumps(steps,separators=(',',':')).encode()).hexdigest()
    stat['cpu_s']=time.process_time()-start
    print(stat)
    if args.record:(HERE/'table.json').write_text(json.dumps(stat,indent=2)+'\n')
    elif args.solve:
        old=json.loads((HERE/'table.json').read_bytes())
        assert all(stat[k]==v for k,v in old.items() if k!='cpu_s')

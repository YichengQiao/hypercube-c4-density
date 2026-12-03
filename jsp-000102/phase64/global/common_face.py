"""Probe the common six-face containing the three prescribed full vertices."""
from itertools import combinations
from math import comb
import argparse,time,json
def run(l,c,slack,limit):
    from pysat.card import CardEnc,EncType
    from pysat.formula import CNF,IDPool
    from pysat.solvers import Glucose4
    cap=max(s for s in range(161) if 4*s+2*c<=632+5*l and (s+l-c-32)%3==0)-3*slack
    pool=IDPool();cn=CNF()
    def e(x,i):return pool.id(('edge',x&~(1<<i),i))
    def equiv(v,ls):
        for x in ls:cn.append([-v,x])
        cn.append([v,*(-x for x in ls)])
    for i,j in combinations(range(6),2):
        for x in range(64):
            if x&(1<<i|1<<j):continue
            cn.append([-e(x,i),-e(x,j),-e(x^1<<i,j),-e(x^1<<j,i)])
    vside=[x for x in range(64) if not x.bit_count()%2];low=[]
    for x in vside:
        dirs=[e(x,i) for i in range(6)]
        if x in ((0,15,51,60) if c==4 else (0,15,51)):
            for v in dirs:cn.append([v])
        else:cn.append([-v for v in dirs])
        z=pool.id(('low',x));low.append(z)
        for term in combinations(dirs,3):cn.append([-z,*[-a for a in term]])
        for term in combinations(dirs,4):cn.append([z,*term])
    cn.extend(CardEnc.equals(low,l,vpool=pool,encoding=EncType.seqcounter).clauses)
    holes=[]
    for dirs in combinations(range(6),3):
        mask=sum(1<<j for j in dirs)
        for y in range(64):
            if y&mask:continue
            ss=[]
            for x in vside:
                if x&~mask!=y:continue
                v=pool.id(('star',x,mask));ss.append(v);equiv(v,[e(x,i) for i in dirs])
            z=pool.id(('hole',y,mask));holes.append(z);equiv(z,[-s for s in ss])
    cn.extend(CardEnc.atmost(holes,160-cap,vpool=pool,encoding=EncType.seqcounter).clauses)
    with Glucose4(bootstrap_with=cn.clauses) as g:
        g.conf_budget(limit);t=time.process_time();s=g.solve_limited()
        print(l,c,'threshold',cap,s,g.accum_stats()['conflicts'],round(time.process_time()-t,3),flush=True)
        if s:
            nn=g.get_model();pos=set(z for z in nn if z>0);m=[sum(1<<i for i in range(6) if e(x,i) in pos) for x in vside]
            return m
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int,default=5000);args=ap.parse_args()
    for l in (0,1):
        for c in (3,4):run(l,c,0,args.limit)

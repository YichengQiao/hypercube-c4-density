"""Exact fixed-direction dynamic programs for all 1,120 Q4s around a regular 302 board."""
import argparse, hashlib, json, os, subprocess, sys, time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm
from pathlib import Path
import numpy as np
from charges import ROOT,SOURCE
J=ROOT.parents[1]
UP=J/'phase61/upper'
sys.path.insert(0,str(UP))
import audit
sys.path.insert(0,str(J/'phase62/global'))
from shore import baseline

def main(record,oracle=None):
    import resource
    start=time.monotonic();cpu=time.process_time()
    original=json.loads((UP/'pricing.json').read_bytes())['checked']
    can=audit.canonical_q3()
    adj=[]
    for g in json.loads(SOURCE.read_bytes())['classes']:
        adj.append(bytes(sum(((g[i]>>((x%(1<<i))+((x>>(i+1))<<i)))&1)<<i
                             for i in range(7)) for x in range(128)))
    terms=[list(audit.cells(a,4)) for a in adj]
    if oracle:
        # Place the three verified upstream files in the path expected by the original literal evaluator.
        import tempfile,shutil
        td=tempfile.TemporaryDirectory(); p=Path(td.name)/'sources/upper683';p.mkdir(parents=True)
        for name in ('independent_q4.cpp','oracle_matrices.txt','oracle_linear.txt'):
            shutil.copyfile(oracle/name,p/name)
        audit.J=Path(td.name)/'jsp-000102'
    score=audit.literal({w for terms1 in terms for w,axes,base in terms1},original)
    missing=-(1<<59)
    opt=defaultdict(list)
    for code,v,*line in original['joint']:
        opt[code].extend((v,d,x) for d,x in enumerate(line) if x>missing)
    low=-(1<<56)
    assert all(low//32<z<=0 for tab in opt.values() for v,d,z in tab)
    @lru_cache(maxsize=None)
    def crossing(codes,target):
        old=np.full((86,target+1),low,dtype=np.int64);old[0,0]=0
        for code in codes:
            new=np.full_like(old,low)
            for v,d,w in opt[code]:
                dest=new[v:,d:]
                np.maximum(dest,old[:86-v,:target+1-d]+w,out=dest)
            old=new
        assert old[85,target]>low
        return int(old[85,target])
    edge=dict(original['byedge'])
    @lru_cache(maxsize=None)
    def far(t):
        values={0:0}
        for _ in range(8):
            nex={}
            for s,w in values.items():
                for e,z in edge.items():
                    if s+e<=t:nex[s+e]=max(nex.get(s+e,low),w+z)
            values=nex
        return values[t]
    H,B,coeff,_=baseline()
    N=np.asarray(H);full=N[:,8];price=N@np.array([678,480,282,144,54,0,0,90,354])
    odd=np.array([0,28,44,52,0,0,0])[full]
    for t in range(9):
        tail=N@[max(t-d,0) for d in range(9)]
        ok=(8*t-36)*full[:,None]<=tail[None,:];B&=ok&ok.T
    admissible=price+3*odd<=1278; B&=admissible[:,None]&admissible[None,:]
    assert int(B.sum())==199297
    den=original['den']; threshold=Fraction(original['base'])
    scale=lcm(*(z.denominator for z in coeff))
    prices=np.array([sum(int(v*scale)*m for v,m in zip(coeff,row)) for row in H],dtype=np.int64)
    joint=prices[:,None]+prices[None,:]
    def compatible(local):
        lower=np.zeros(len(N),dtype=np.int32);small=lower.copy();ok=lower==0
        for d in range(8):
            lower=np.maximum(0,local[d]+lower-N[:,d]);ok&=lower<=local[d];small+=lower
        ok&=lower<=N[:,8]
        upper=np.minimum(local[7],N[:,8]);large=upper.copy()
        for d in reversed(range(7)):
            upper=np.minimum(local[d],N[:,d+1]-local[d+1]+upper);large+=upper
        return small,large,ok
    result=[]
    for r,a in enumerate(adj):
        far_dirs=[43]*3+[39]*3+[50]
        code_by_axes=defaultdict(list)
        for w,axes,base in audit.cells(a,3):
            code_by_axes[axes].append(can[w])
        cross=[crossing(tuple(sorted(v)),sum(far_dirs[j] for j in k)) for k,v in code_by_axes.items()]
        far_scores=[far(sum(far_dirs[j] for j in axes)) for axes in combinations(range(7),4)]
        near=sum(score[w] for w,_,_ in terms[r])
        total=near+sum(cross)+sum(far_scores)
        cutoff=2*scale*(threshold-Fraction(total,1120*den));lim=-(-cutoff.numerator//cutoff.denominator)
        charges=108 if r in (0,9) else 126 if r<=4 else 144
        good=price+3*odd+charges<=1278
        lo,hi,ok=compatible(Counter(a[x].bit_count() for x in range(128) if x.bit_count()%2==0))
        los,his,oks=compatible(Counter(a[x].bit_count() for x in range(128) if x.bit_count()%2))
        cover=B&ok[:,None]&oks[None,:]&(lo[:,None]+los[None,:]<=85)&(hi[:,None]+his[None,:]>=85)
        after=cover&good[:,None]&good[None,:]
        final=after&(joint>=lim)
        result.append(dict(root=r,near=near,cross=cross,far=far_scores,raw=total,integer_cut=lim,
                    degree_compatible=int(cover.sum()),after_six=int(after.sum()),after_flag=int(final.sum()),
                    surviving_by_full_count=[int((final&(full[:,None]+full[None,:]==v)).sum()) for v in range(4)],
                    survivor_sha256=hashlib.sha256(np.packbits(final.ravel(),bitorder='little').tobytes()).hexdigest()))
    data=dict(roots=result,price_denominator=den,endpoint_scale=scale,oriented_problems=crossing.cache_info().currsize)
    ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu_seconds=round(time.process_time()-cpu+ch.ru_utime+ch.ru_stime,3),wall_seconds=round(time.monotonic()-start,3),
              max_rss_kib=max(ch.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    dst=ROOT/'oriented.json'
    if record:dst.write_text(json.dumps(dict(checked=data,cost=cost),indent=1)+'\n')
    else:assert data==json.loads(dst.read_bytes())['checked']
    print([(z['root'],z['degree_compatible'],z['after_six'],z['after_flag']) for z in result],cost)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--oracle-dir',type=Path)
    a=p.parse_args();main(a.record,a.oracle_dir)

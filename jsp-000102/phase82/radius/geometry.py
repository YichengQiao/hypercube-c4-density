"""Rebuild upper-layer charts and all admissible placements for a specified split."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
from rows import groups
from functools import cache
from itertools import combinations_with_replacement,permutations

@cache
def generates(s,R):
    orbits=set()
    for columns in combinations_with_replacement(range(1<<(s-1)),7):
        vs=[0]+[sum(((col>>j)&1)<<i for i,col in enumerate(columns)) for j in range(s-1)]
        if len(set(vs))!=s or 7*s-sum((p^q).bit_count()==1 for p in vs for q in vs)!=R:continue
        def code(order):
            cols=sorted(sum(((x^order[0])>>i&1)<<j for j,x in enumerate(order)) for i in range(7))
            return tuple(sorted(sum(((c>>j)&1)<<i for i,c in enumerate(cols)) for j in range(s)))
        orbits.add(min(code(order) for order in permutations(vs)))
    return sorted(orbits)
def build(tmp):
    for a,b in [('seed','seed'),('inverse','join')]:
        subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',HERE/f'{a}.cpp','-o',tmp/b],check=True)
    for n,d in ((11,28),(12,30)):
        assert subprocess.check_output([tmp/'seed',str(n),str(d)])==b''

def pilot(tmp):
    ts=groups(19)
    S={}
    for d,n in sorted(set((a,k) for _,a,b,k,l,*_ in ts)|set((b,l) for _,a,b,k,l,*_ in ts)):
        S[d,n]=[list(map(int,r.split())) for r in subprocess.check_output([tmp/'seed',str(n),str(d)]).splitlines()]
    stat=[]
    for v,a,b,k in sorted({tuple(r[:4]) for r in ts}):
        W=[r for r in ts if r[:4]==[v,a,b,k] and S[a,k] and S[b,r[4]]]
        if not W:continue
        seeds=[[f,n,*w] for f,n in sorted({(a,k),*((b,r[4]) for r in W)}) for w in S[f,n]]
        boxes=[r[:6]+list(shore) for r in W for per in r[6] for shore in (generates(r[5],per) if r[5] else [()])]
        buf=''.join(' '.join(map(str,x))+'\n' for x in [[len(seeds)],*seeds,*boxes])
        ret=subprocess.run([tmp/'join',str(v),str(a),str(b),'all'],input=buf,text=True,capture_output=True,timeout=16)
        assert not ret.returncode,ret.stderr
        trace=[]
        for line in ret.stdout.splitlines():
            key,*val=line.split()
            trace.append([key,*map(int,val)])
        print(v,a,k,*(r for r in trace if r[0]=='total'),flush=True)
        stat.append([v,a,b,k,trace])
    return dict(rows=ts,counts=[[*k,len(a)]for k,a in sorted(S.items())],results=stat)

if __name__=='__main__':
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);build(tmp);result=pilot(tmp)
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    name=HERE/'pilot.json.gz'
    if '--record'in sys.argv:
        name.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
    else:assert result==json.loads(gzip.decompress(name.read_bytes()))
    print('cpu',time.process_time()+sum(u[:2]),'wall',time.monotonic()-start,'peak',u.ru_maxrss)

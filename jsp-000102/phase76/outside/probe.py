"""Hitting-set relaxation of all extendible squares in an axis board."""
from screen import *
from pathlib import Path
import json,time,sys,highspy as hp
def key(x,j):return (x&~(1<<j))*8+j
old={key(x,(x^y).bit_length()-1) for x,y in E}
univ={key(x,j)for x in range(256)for j in range(8)}
squares=[]
for x in range(256):
 for a,b in combinations(range(8),2):
  if not(x>>a&1 or x>>b&1):
   squares.append({key(x,a),key(x,b),key(x^(1<<a),b),key(x^(1<<b),a)})
assert len(univ)==1024 and len(old)==679 and len(squares)==1792
def board(ds,drop=False):
    mut={e for e in univ if e%8 in ds}
    cand=mut|old
    if drop:mut=cand.copy()
    cols=sorted(mut);mp={e:i for i,e in enumerate(cols)}
    rows={i:tuple(mp[e]for e in sorted(s&mut)) for i,s in enumerate(squares)if s<=cand}
    return len(cand),cols,rows
def optimize(cols,rows,integer=False,cap=1.):
    h=hp.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    n=len(cols);h.addVars(n,[0]*n,[1]*n)
    h.changeColsCost(n,list(range(n)),[1]*n)
    for f in rows.values():h.addRow(1,hp.kHighsInf,len(f),f,[1]*len(f))
    if integer:
       h.changeColsIntegrality(n,list(range(n)),[1]*n)
       q=hp.HighsSolution();q.col_value=[int(x not in old)for x in cols]
       h.setSolution(q);h.setOptionValue('time_limit',cap)
    h.run();return h
if __name__=='__main__':
    t=time.process_time()
    for k in [4,5]:
        vals=[]
        for ds in combinations(range(8),k):
            n,cols,rows=board(ds,'--drop'in sys.argv)
            s=optimize(cols,rows)
            vals.append(n-s.getObjectiveValue())
        print(k,min(vals),max(vals),sum(v>=683-1e-5 for v in vals),time.process_time()-t)

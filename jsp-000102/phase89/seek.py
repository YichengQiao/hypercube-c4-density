import gzip
from pathlib import Path
def edge(x,i):return 8*(x&~(1<<i))+i
def sq(e,j):
    x,i=divmod(e,8)
    return [e,edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j)]
def faces(f):return (sq(f,k)for k in range(8)if k!=f%8)
for p in sorted((Path(__file__).parent/'words').glob('*.gz')):
 for ix,line in enumerate(gzip.open(p)):
    d,*w=map(int,line.split());m,a=w[:7],set(w[7:])
    forced=[[f for f in s]for e in m for s in faces(e)if a.intersection(s)]
    if len(forced)!=22:continue
    fixed={f:s for s in forced for f in s if f not in a}
    for f in sorted(fixed):
      for s in faces(f):
        if all(g in fixed for g in s):
          print(p,ix,line,s,[fixed[g]for g in s]);quit()

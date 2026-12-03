from pathlib import Path
from collections import Counter
import sys
P=Path(__file__).resolve().parent
B=P.parents[1]/'phase74/direct'
sys.path.insert(0,str(B))
from bank import bank
def sizes(work):
  for k in (4,5):
    c=Counter()
    prev=None
    for row in (work/f'{k}.out').open():
      a=row.split();w=tuple(a[:6]+a[7:12])
      if prev==w:continue
      prev=w
      q=tuple(sorted(map(int,a[-6:-1])))+(38,)
      c[q]+=1
    for q,n in sorted(c.items()):print(k,q,n,bank([q])[2])
if __name__=='__main__':sizes(Path(sys.argv[1]))

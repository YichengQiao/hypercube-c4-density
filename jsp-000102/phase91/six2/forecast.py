"""Counts only. No exclusions at distance four."""
from run2 import *
import inspect
def radius4():
 src=inspect.getsource(groups.generate)
 src=src.replace('!=6:','!=4:').replace('count()==6 and','count()==4 and')
 src=src.replace('assert len(groups)=={7:52,2:65}[k]','assert k==2').replace('=={7:384,2:215}[k]','==4171')
 ctx=groups.__dict__.copy()
 exec(src,ctx)
 return ctx['generate'](2)
def go(G,mx):
 h=Counter()
 for ls in G.values():
    pool=set(ls)
    while pool:
       g=min(pool);pool.remove(g)
       xs=[g]
       while len(xs)<4:
          v=next((u for u in sorted(pool) if all((x^u).bit_count()<=mx for x in xs)),None)
          if v is None:break
          xs.append(v)
          pool.remove(v)
       h[len(xs)]+=1
 print(len(G),len([g for g in G.values()if len(g)==1]),max(map(len,G.values())),sum(h.values()),sorted(h.items()))
 print("distinct pairs",len(set(u%2**384 for ls in G.values()for u in ls)))
if __name__=='__main__':
 gs=radius4()
 for n in (2,4):go(gs,n)

"""Group distance-four words by 302-edge supersets. No exclusions."""
from transfer import *
def go(k):
 s=inspect.getsource(groups.generate)
 s=s[:s.index(' assert len(groups)==')].replace('!=6:','!=4:').replace('count()==6','count()==4')+' return groups\n'
 ctx=groups.__dict__.copy();exec(s,ctx)
 F=ctx['generate'](k)
 for b in [299,301,303]:
    gs={u:set(v)for u,v in F.items()if u.bit_count()==b}
    h=Counter();gc=Counter()
    for u,words in gs.items():
       while words:
          opts={}
          for v in words:
             rem=u & ~v
             while rem:
                z=rem&-rem;rem-=z
                opts.setdefault(v|z,[]).append(v)
          key=min(opts,key=lambda q:(-len(opts[q]),q))
          covered=opts[key]
          h[len(covered)]+=1
          words.difference_update(covered)
    print(k,b,len(gs),sum(h.values()),sorted(h.items()))
if __name__=='__main__':
 for k in (2,7):go(k)

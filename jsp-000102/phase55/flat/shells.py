"""Certify the first failures after dropping eligible sides of a Q7."""
from itertools import combinations
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json,sys,time
from flat import HERE,J,old,restrictions,options,join,sections

def shells(data,holes,keep=None):
    five=restrictions(data,5);six=restrictions(data,6);out=[]
    @lru_cache(None)
    def valid(w):
        return any(old.isos(t,w) for t in six)
    for base,high in sorted(six.items()):
        T=options(base,6,five);rest=set()
        ks={v|(t<<64) for v,t in high}
        for dropped in combinations(range(12),holes):
            boards,_=join([s for i,s in enumerate(T) if i not in dropped])
            rest.update(boards-ks)
        score=Counter();witness=None
        for w in rest:
            d=sum(w&m not in allowed for m,allowed in T)+int(not valid(w>>64))
            score[d]+=1
            if keep is not None:
                (_,ep),(_,other)=old.geometry(7,(6,))
                word=old.lift(base,ep)|old.lift(w>>64,other)|((w&((1<<64)-1))<<384)
                keep.setdefault(d,set()).add(word)
            if witness is None or d<witness[0]:
                witness=(d,w)
        out.append([hex(base),sorted(score.items()),None if witness is None else [witness[0],hex(witness[1])]])
    return out
if __name__=='__main__':
    st=time.process_time();dat=json.loads((J/'phase53/price/physical.json').read_bytes());k=int(sys.argv[1]);out=shells(dat,k)
    c=Counter()
    for _,row,_ in out:c.update(dict(row))
    print(k,c,time.process_time()-st)

from pathlib import Path
import sys,itertools,time,json
sys.path.insert(0,str(Path(__file__).parents[2]/'distance'))
from control import *
def search():
    start=time.process_time()
    seen=set()
    active=[find()]
    base=seed()-{LONE}|{(37,165)}
    known=[base,base^{e for e in es if 37 in e}]
    for g in active:
        blk={e:[] for e in universe-g}
        for _,f in faces:
            r=f-g
            if len(r)==1:blk[next(iter(r))].append(f&g)
        for e,r in sorted(blk.items(),key=lambda a:(len(a[1]),a[0])):
            if len(g)-len(r)<678:continue
            for gone in itertools.product(*map(sorted,r)):
                p=(g|{e})-set(gone)
                h=tuple(sorted(p^active[0]))
                if h in seen:continue
                seen.add(h)
                if len(p)>=680:active.append(p)
                if time.process_time()-start>6:
                    print("timeout",len(seen));return
                def too_small(b):
                    k=p-b
                    return len(k)<4 or max(Counter(a^s for a,s in k).values())>len(k)-3
                if any(too_small(b) for b in known):continue
                if all(solve({q for q in p if q[1]^q[0]!=1<<i},8)is None for i in [1,3,6,0,2,4,5,7]):
                    print(len(p),p-seed(),seed()-p,time.process_time()-start)
                    return p
                if time.process_time()-start>9:
                    print("timeout",len(seen));return
    print("exhausted",len(seen))
if __name__=='__main__':search()

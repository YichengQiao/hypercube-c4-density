"""Parallel cells inside the support of an individual crossing-mask period."""
from audit import caps
from collections import defaultdict
def upper(d):
    tab=caps(d)
    n=1<<d
    best={}
    for m in range(1<<n):
        if any(((m>>x)^(m>>(x^(n-1))))&1 for x in range(n//2)):continue
        u=m.bit_count();best[u]=max(best.get(u,0),tab[m])
    dp={0:0}
    for _ in range(128//n):
        nxt={}
        for t,k in dp.items():
            for w,v in best.items():
                if t+w<=40:nxt[t+w]=max(nxt.get(t+w,0),k+v)
        dp=nxt
    return best,dp[40]
if __name__=="__main__":
    for d in range(1,5):print(d,upper(d),85*d)

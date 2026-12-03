"""Size the next signed 446 projection before materializing normal-pair assignments."""
from collections import Counter
from functools import cache
from itertools import combinations,product
from pathlib import Path
import sys,json,time
R=(0,15,113)
def options(i,ei):
    pairs=[tuple(sum(all((x>>t&1)==s for t,s in zip((i,j),sign)) for x in R)
          for sign in product(range(2),repeat=2)) for j in range(8) if i!=j]
    odd=[sum(v%2 for a in pairs for v in a[2*b:2*b+2]) for b in range(2)]
    k=[sum((x>>i&1)==b for x in R) for b in range(2)]
    ai=(sum(odd)-7)//2
    v=[]
    for L in range(8):
        m,r=divmod(8*ei-635-ai-L,5)
        if r:continue
        for p in range(L+1):
            for t in range(m+1):
                q=[divmod(4888-37*k[b]-odd[b]-2*([L-p,p][b])-10*([m-t,t][b]),16) for b in range(2)]
                if all(n==0 and 0<=f<=304 for f,n in q) and sum(f for f,_ in q)==683-ei:
                    v.append((L,p,m-t,t,q[0][0],q[1][0]))
    return v
def main():
    rows=[]
    for h in (0,1,7):
        dp=Counter({(0,0,0):1}); opts=[]
        for i in range(8):
            vs=options(i,88 if h==i else 85);opts.append(vs)
            nxt=Counter()
            for (L,c,g),num in dp.items():
                for l,p,a,b,f,z in vs:
                    if L+l<=14:nxt[L+l,c+int(i!=h and max(f,z)>=302),g+a+b]+=num
            dp=nxt
        final=sorted((c,v) for (l,c,m),v in dp.items() if l==14 and m==68)
        rows.append(dict(heavy=h,at_least_302_counts=final,half_domains=opts))
    data=json.loads(json.dumps(rows));f=Path(__file__).with_name('front446.json')
    if '--record' in sys.argv:f.write_text(json.dumps(data,separators=(',',':'))+'\n')
    else:assert data==json.loads(f.read_bytes())
    print([(v['heavy'],v['at_least_302_counts']) for v in data])
if __name__=='__main__':main()


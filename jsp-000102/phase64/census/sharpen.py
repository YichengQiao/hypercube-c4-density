"""Propagate all physical squares plus exact marginal consistency in saturated rows."""
from consistency import *
from collections import Counter
from itertools import permutations
from functools import lru_cache
def square_clauses(g,h):
    def var(x,k):
        if k==7:return 1<<(384+x%128)
        y=x%128;b=rem(y,k)
        if x<128:return bool(g[k]>>b&1)
        if k==6:return not bool(h>>(x%64)&1)
        return 1<<(64*k+b)
    small=set()
    for k in range(8):
        for j in range(k):
            for x in range(256):
                if x&(1<<j|1<<k):continue
                c=[var(x,k),var(x,j),var(x^(1<<j),k),var(x^(1<<k),j)]
                if any(v is False for v in c):continue
                a=sum(v for v in c if v is not True);assert a
                small.add(a)
    return sorted(small)
def available(options,mp,yes,no):
    a=sum((yes>>v&1)<<j for j,v in enumerate(mp));b=sum((no>>v&1)<<j for j,v in enumerate(mp))
    return [w for w in options if (w&a)==a and (w&b)==0]
@lru_cache(100000)
def directional(p,z):
    return tuple(((z>>(8*j))&255).bit_count() for j in list(permutations(range(3)))[p])
def supports(rows,target):
    def add(prev,poss):
        return {(x+a,y+b,z+c) for x,y,z in prev for a,b,c in poss if x+a<=target[0] and y+b<=target[1] and z+c<=target[2]}
    start=[{(0,0,0)}]
    for ss in rows:start.append(add(start[-1],ss))
    if target not in start[-1]:return None
    end={(0,0,0)};out=[]
    for j in reversed(range(8)):
        accept=set()
        for a,b,c in rows[j]:
            if any((target[0]-x-a,target[1]-y-b,target[2]-z-c) in end for x,y,z in start[j]):accept.add((a,b,c))
        out.append(accept);end=add(end,accept)
    return out[::-1]
def main():
    st=time.process_time();gs=json.loads((D/'facet302.json').read_bytes())['classes'];ls=[layout(g) for g in gs]
    slots,_=readslots();front={(i,h):(int(a,16),int(b,16)) for i,h,a,b in json.loads(gzip.decompress((D/'consistent302.json.gz').read_bytes()))}
    stats=Counter();out=[];tris=list(combinations(range(6),3))
    for i,h,tight in boards(True):
        if (i,h) not in front:continue
        yes,no=front[i,h];clauses=square_clauses(gs[i],h)
        goals=[(l,tuple(goal[:3]),[(ls[i][l][j],p,slots[w,m]) for j,(w,m,p) in enumerate(row)]) for l,row,goal in tight]
        def propagate(yes,no):
            while True:
                prev=(yes,no)
                for bad in clauses:
                    a=bad&~yes
                    if not a:return 0,0,'square'
                    if a&(a-1)==0:no|=a
                if yes&no:return 0,0,'forced'
                for k,t in enumerate((43,43,43,39,39,39,85)):
                    region=((1<<(128 if k==6 else 64))-1)<<(64*k)
                    if (yes&region).bit_count()>t or (region&~no).bit_count()<t:return 0,0,'counts'
                    if (yes&region).bit_count()==t:no|=region&~yes
                    if (region&~no).bit_count()==t:yes|=region&~no
                for l,target,cs in goals:
                    opt=[available(words,mp,yes,no) for mp,p,words in cs]
                    if not all(opt):return 0,0,'cell'
                    role=[{directional(p,z) for z in fam} for fam,(_,p,_) in zip(opt,cs)]
                    allowed=supports(role,target)
                    if allowed is None:return 0,0,'sum'
                    for (mp,p,_),ss,fam in zip(cs,allowed,opt):
                        a=ALL;u=0
                        for z in fam:
                            if directional(p,z) in ss:a&=z;u|=z
                        yes|=scatter(a,mp);no|=scatter(ALL^u,mp)
                    if yes&no:return 0,0,'overlap'
                if (yes,no)==prev:return yes,no,'open'
        yes,no,result=propagate(yes,no);stats[result]+=1
        if result=='open':out.append([i,h,hex(yes),hex(no)])
    print('dispositions',dict(stats),'cpu',round(time.process_time()-st,3),flush=True)
    raw=json.dumps(out,separators=(',',':')).encode();f=D/'sharp302-open.json.gz'
    if '--record' in sys.argv:f.write_bytes(gzip.compress(raw,mtime=0))
    else:assert gzip.decompress(f.read_bytes())==raw
if __name__=='__main__':main()

"""Rebuild all domain and square propagation from the independently localized physical words."""
from layout302 import *
from collections import defaultdict
RANGES=[((1<<(128 if j==6 else 64))-1)<<(64*j) for j in range(7)]
GOAL=(43,43,43,39,39,39,85)
FULL=(1<<40)-1
def codes(u):
    while u:
        t=u&-u;yield t.bit_length()-1;u-=t
def scatter(w,mp):return sum(1<<mp[j] for j in codes(w))
def local(z,mp):return sum((z>>x&1)<<i for i,x in enumerate(mp))
class Table:
    def __init__(self,words):
        self.size=len(words);self.all=(1<<len(words))-1
        self.sums=defaultdict(int);by=[[] for _ in range(40)];cons=FULL;union=0
        for i,q in enumerate(words):
            v=((q&255).bit_count(),(q>>8&255).bit_count(),(q>>16&255).bit_count())
            self.sums[v]|=1<<i;cons&=q;union|=q
            for j in codes(q):by[j].append(i)
        def packed(xs):
            b=bytearray((len(words)+7)//8)
            for i in xs:b[i//8]|=1<<(i%8)
            return int.from_bytes(b,'little')
        self.bits=[packed(xs) for xs in by];self.one=cons;self.zero=FULL^union
    def allowed(self,one,zero):
        a=self.all
        for j in codes(one):a&=self.bits[j]
        for j in codes(zero):a&=~self.bits[j]
        return a
    def forces(self,a,one,zero):
        x=y=0
        for j in codes(FULL&~(one|zero)):
            v=self.bits[j]&a
            if v==0:y|=1<<j
            elif v==a:x|=1<<j
        return x,y
def physical_squares(g,h):
    def status(x,k):
        if k==7:return int(384+x)
        pos=sid[(x%128,(x%128)^(1<<k))];t=x>>7
        if not t:return bool(g[k]>>(pos%64)&1)
        if k==6:return not(h>>(x%64)&1)
        return int(pos)
    squares=set()
    for y in range(256):
        for x in range(y):
            d=x^y
            if (x&y)!=x or d.bit_count()!=2:continue
            a=(d&-d).bit_length()-1;b=d.bit_length()-1
            q=(status(x,a),status(x,b),status(x^(1<<a),b),status(x^(1<<b),a))
            if False in [z for z in q if type(z) is bool]:continue
            w=sum(1<<z for z in q if type(z) is int);assert w
            squares.add(w)
    return squares
def counts(y,n):
    for a,s in zip(RANGES,GOAL):
        low=(a&y).bit_count();hi=(a&~n).bit_count()
        if low>s or hi<s:return 0,0,False
        if low==s:n|=a&~y
        if hi==s:y|=a&~n
    return y,n,True
def encode(v):return v[0]+128*v[1]+16384*v[2]
@cache
def good_sums(rows,goal):
    ds=[[(encode(v),v) for v in tt] for tt in rows]
    def layer(a,vs):
        return {p+q for p in a for q,_ in vs}
    pre=[{0}];suf=[{0}]
    for z in ds:pre.append(layer(pre[-1],z))
    target=encode(goal)
    if target not in pre[-1]:return None
    for z in reversed(ds):suf.append(layer(suf[-1],z))
    out=[]
    for i,vs in enumerate(ds):
        a,b=pre[i],suf[7-i]
        if len(a)>len(b):a,b=b,a
        out.append({v for q,v in vs if any(target-q-x in b for x in a)})
    return out
def audit(save):
    t=cpu();cap,graphs,book=inputs()
    tables={}
    for raw in gzip.decompress((P/'slot302.txt.gz').read_bytes()).splitlines():
        w,h,*words=map(int,raw.split());tables[w,h]=Table(words)
    cons={(i,h):(int(y,16),int(n,16)) for i,h,y,n in json.loads(gzip.decompress((P/'consistent302.json.gz').read_bytes()))}
    sharp={(i,h):(int(y,16),int(n,16)) for i,h,y,n in json.loads(gzip.decompress((P/'sharp302-open.json.gz').read_bytes()))}
    fr=json.loads(gzip.decompress((P/'optimal302-open.json.gz').read_bytes()));passed1={};passed2={};tot=Counter()
    @cache
    def loc(i,l,j,w,localh):
        mp=chart(graphs[i])[l][j][3];table=tables[w,localh]
        return mp,table,scatter(table.one,mp),scatter(table.zero,mp)
    for i,h in fr:
        tight=physical_tight(i,h,graphs,cap);cells=[];pars=[];y=n=0
        for l,sp,goal in tight:
            part=[]
            for j,(w,m,p) in enumerate(sp):
                mp,table,one,zero=loc(i,l,j,w,m);y|=one;n|=zero
                cells.append((mp,table));part.append((mp,table,p))
            pars.append((goal[:3],part))
        if y&n:tot['initial']+=1;continue
        cells.sort(key=lambda z:z[1].size)
        def propagate1(y,n):
            for _ in range(6):
                prev=y,n;y,n,ok=counts(y,n)
                if not ok:return None
                for mp,tt in cells:
                    localyes=local(y,mp);localno=local(n,mp);a=tt.allowed(localyes,localno)
                    if not a:return None
                    force,ban=tt.forces(a,localyes,localno)
                    y|=scatter(force,mp);n|=scatter(ban,mp)
                if prev==(y,n):break
            return y,n
        r=propagate1(y,n)
        if r is None:tot['local']+=1;continue
        y,n=r;passed1[i,h]=r
        cs=physical_squares(graphs[i],h)
        def propagate2(y,n):
            while True:
                prev=y,n
                for q in cs:
                    free=q&~y
                    if not free:return None
                    if (free&(free-1))==0:n|=free
                if y&n:return None
                y,n,ok=counts(y,n)
                if not ok:return None
                for target,part in pars:
                    localdata=[];roles=[]
                    for mp,tt,p in part:
                        one=local(y,mp);zero=local(n,mp);a=tt.allowed(one,zero)
                        if not a:return None
                        choices={tuple(v[z] for z in p):val for v,val in tt.sums.items() if val&a}
                        localdata.append((mp,tt,a,one,zero,choices));roles.append(tuple(sorted(choices)))
                    allow=good_sums(tuple(roles),target)
                    if allow is None:return None
                    for (mp,tt,a,one,zero,choices),vals in zip(localdata,allow):
                        m=0
                        for v in vals:m|=choices[v]
                        a&=m;assert a
                        force,ban=tt.forces(a,one,zero);y|=scatter(force,mp);n|=scatter(ban,mp)
                    if y&n:return None
                if prev==(y,n):return y,n
        v=propagate2(y,n)
        if v is not None:passed2[i,h]=v
    assert passed1==cons and passed2==sharp
    results=dict(input=len(fr),initial=tot['initial'],other_local=tot['local'],consistent=len(passed1),sharp=len(passed2),
        exact_fixed_bits_compared=sum(len(v) for v in (passed1,passed2))*512)
    cost=dict(cpu_s=round(cpu()-t,3),peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    finish("propagate302",results,cost,save);print(results,cost)
if __name__=="__main__":audit("--record" in sys.argv)

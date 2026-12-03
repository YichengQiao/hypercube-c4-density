import itertools,json,time,sys,gzip,subprocess,functools,tempfile,collections
from pathlib import Path
D=Path(__file__).resolve().parent
C=[80,85,90,95,100,101,104,107,108,109,110,111]+[112]*21
def price(k):return min(32+4*k,40+k-k%2,48)
def parts(n,m):
    if m==1:yield (n,);return
    for x in range(n+1):
        for row in parts(n-x,m-1):yield (x,)+row
def cases():
    for u,v,w in itertools.combinations_with_replacement([4,5],3):
        for t in range(u+1):
            k=[4+u+v+w-t,12-u-v+t,12-u-w+t,u-t,12-v-w+t,v-t,w-t,t]
            if max(k)<=16 and sum(map(price,k))>=340:yield [u,v,w,t],k
def atlas():
    half=[[sum(1<<x for x in range(32) if not x>>(j-(j>d))&1) for d in range(6)] for j in range(6)]
    out=set()
    for n in (131,132):
        gs=json.loads(gzip.decompress((D.parents[1]/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
        for row in gs:
            r=row[:6];ss=list(map(int.bit_count,r))
            for h,t in enumerate(ss):
                if t not in (24,25):continue
                for j,c in enumerate(ss):
                    if h==j:continue
                    l=half[j];ka=16-(r[h]&l[h]).bit_count();kb=32-t-ka
                    a=sum((r[z]&l[z]).bit_count() for z in range(6) if z not in (h,j))
                    b=n-t-c-a
                    out.add((ka,kb,a,b,c));out.add((kb,ka,b,a,c))
    return out
def combinations(k,s,caps,allowed):
    half=[sum(s[x] for x in range(8) if x>>i&1) for i in range(3)]
    options=[]
    for b in (1,2,4):
        xs=[x for x in range(8) if not x&b]
        c=[caps[b,x] for x in xs]
        good=[]
        for d in parts(sum(c)-85,4):
            a=[x-y for x,y in zip(c,d)]
            valid=True
            for z,x in zip(a,xs):
                y=x+b;q=k[x]+k[y];e=z+s[x]+s[y]
                if q in (7,8) and e+32-q>=131 and (k[x],k[y],s[x],s[y],z) not in allowed:valid=False
                if e==112 and z%2:valid=False
            if not valid:continue
            near=tuple(sum(v for x,v in zip(xs,a) if x>>i&1) for i in range(3))
            if any(not 38<=z<=44 for i,z in enumerate(near) if b!=1<<i):continue
            good.append((near,a))
        options.append(good)
    for arr in itertools.product(*options):
        for i in range(3):
            e=half[i]+sum(y[0][i] for y in arr)
            if not 246<=e<=248:break
            ok=True
            for j in range(3):
                if i==j:continue
                col=arr[j][0][i]
                if col<e-208:ok=False
                if e==248 and col%2:ok=False
                if e==246 and col==38 and k[(1<<i)+(1<<j)]+k[7]==4:ok=False
            if not ok:break
        else:yield [v[1] for v in arr]
def banks():
    with tempfile.TemporaryDirectory() as td:
        p=Path(td)/'pair'
        subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'bank.cpp','-o',p],check=True)
        data=[]
        for n in (131,132):
            gs=json.loads(gzip.decompress((D.parents[1]/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
            data+=[' '.join(map(str,r[:6]))+'\n' for r in gs]
        output=subprocess.check_output([p],input=''.join(data).encode())
    table={n:set() for n in (131,132)}
    for line in output.splitlines():
        c=tuple(map(int,line.split()));table[sum(c)].add(c)
    return table
def sumquery(i,s,arr):
    a,b=[d for d in range(3) if d!=i]
    def idx(d,x):return [x for x in range(8) if not x>>d&1].index(x)
    return tuple(s[x] for x in (0,1<<a,1<<b,(1<<a)+(1<<b)))+tuple(arr[d][idx(d,z)] for d,r in ((a,b),(b,a)) for z in (0,1<<r))
def main():
    import resource,hashlib
    def cpu():
        r=resource.getrusage(resource.RUSAGE_CHILDREN)
        return time.process_time()+r.ru_utime+r.ru_stime
    start=cpu();rows=[];out=[];allowed=atlas();bk=banks();print('bank sizes',[(k,len(z)) for k,z in bk.items()])
    @functools.lru_cache(None)
    def exists(q):
        n=sum(q);assert 262<=n<=264
        if n==262:return False
        out=[]
        for t in sorted(bk[132]):
            o=tuple(x-y for x,y in zip(q,t))
            if o in bk[n-132]:
                out.append(t)
                if n==263:out.append(o)
        return out
    def consistent(s,arr):
        L=[exists(sumquery(i,s,arr)) for i in range(3)]
        if not all(L):return False
        # The two common Q4 cells and the joining light count in their Q5.
        def first(t):return t[0],t[1],t[4]
        def second(t):return t[0],t[2],t[6]
        # L[0] uses axes 1,2. L[1] uses axes 0,2. L[2] uses axes 0,1.
        pairs={(first(t),second(t)) for t in L[2]}
        return any(second(t)==second(o) and (first(o),first(t)) in pairs for t in L[0] for o in L[1])
    for key,k in cases():
        n=sum(map(price,k))-340;survive=0;first=None
        for d in parts(n,8):
            s=[price(x)-y for x,y in zip(k,d)]
            caps={}
            for b in (1,2,4):
                for x in range(8):
                    if x&b:continue
                    y=x+b;z=k[x]+k[y];caps[b,x]=min(32,16+z,C[z]-s[x]-s[y])
                    while z in (7,8) and caps[b,x]+s[x]+s[y]+32-z>=131 and (k[x],k[y],s[x],s[y],caps[b,x]) not in allowed:
                        caps[b,x]-=1
                if sum(caps[b,x] for x in range(8) if not x&b)<85:break
            else:
                for arr in combinations(k,s,caps,allowed):
                    if not consistent(s,arr):continue
                    survive+=1
                    out.append([key,k,s,arr])
        rows.append([key,survive])
    payload=json.dumps(out,separators=(',',':')).encode()
    ck=dict(cases=rows,sha256=hashlib.sha256(payload).hexdigest(),sizes=[len(bk[131]),len(bk[132])],count=len(out));cost=round(cpu()-start,3)
    if '--record' in sys.argv:
        (D/'base.json.gz').write_bytes(gzip.compress(payload,mtime=0))
        (D/'base.json').write_text(json.dumps(dict(checked=ck,cpu_seconds=cost),indent=1)+'\n')
    else:assert gzip.decompress((D/'base.json.gz').read_bytes())==payload and json.loads((D/'base.json').read_bytes())['checked']==ck
    print(ck,cost)
if __name__=='__main__':main()


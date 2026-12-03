"""Construct and verify explicit square-free graphs. Python 3.10+, GCC C++20."""
import argparse,gzip,hashlib,itertools,json,resource,struct,subprocess,tempfile,time
from pathlib import Path
P=Path(__file__).resolve().parent
def edges(g):
    n=len(g)
    return {(x,x+2**i) for i,a in enumerate(g) for x in range(2**n)
            if not x&2**i and a>>(x%2**i+(x>>(i+1))*2**i)&1}
def pack(E,n=7):
    g=[0]*n
    for x,y in E:
        d=(y-x)
        assert x<y and (x^y)==d and d.bit_count()==1
        g[d.bit_length()-1]|=1<<(x%d+(x//(2*d))*d)
    assert edges(g)==E
    return g
def orient(E,p,s):
    def v(x):return sum(1<<d for i,d in enumerate(p) if x>>i&1)^s
    return {tuple(sorted((v(x),v(y)))) for x,y in E}
def independent(E,n,t,forced=frozenset()):
    forbidden=set()
    for x,y in E:
        if x in forced: forbidden.add(y)
        if y in forced: forbidden.add(x)
    assert not (forbidden&forced)
    avail=set(range(2**n))-forbidden-forced
    L={x for x in avail if x.bit_count()%2==t}
    A={x:[] for x in L}
    for x,y in sorted(E):
        if x not in avail or y not in avail:continue
        if y in L:x,y=y,x
        A[x].append(y)
    mate={}
    def visit(x):
        if x in seen:return False
        seen.add(x)
        for y in A[x]:
            if y not in mate or visit(mate[y]):
                mate[y]=x
                return True
        return False
    for x in sorted(L):
        seen=set()
        visit(x)
    seen=set()
    for x in sorted(L-set(mate.values())):assert not visit(x)
    S=seen|((avail-L)-set(y for x in seen for y in A[x]))|forced
    assert not any(x in S and y in S for x,y in E)
    assert len(S)+len(mate)==len(avail)+len(forced)
    M=sorted(sorted([x,y]) for y,x in mate.items())
    assert all(tuple(z) in E for z in M) and len(set(itertools.chain(*M)))==2*len(M)
    return S,M
def near(raw):
    found={}
    for i,(h,*r) in enumerate(struct.iter_unpack('<Q12I',raw)):
        g=[a+(b<<32)for a,b in zip(r[:6],r[6:])]+[2**64-1-h]
        F=orient(edges(g),[1,2,3,4,5,0,6],0)
        half=[{(x//2,y//2) for x,y in F if x%2==y%2==s} for s in range(2)]
        fixed={x//2 for x,y in F if x^y==1}
        common=half[0]&half[1]
        assert all(not ({x,y}<=fixed) for x,y in common)
        avail=set(range(64))-fixed
        for x,y in common:
            if x in fixed:avail.discard(y)
            if y in fixed:avail.discard(x)
        cnt=0
        choices=itertools.combinations(sorted(avail),38-len(fixed))if fixed else [sorted(independent(common,6,0)[0])[:38]]
        for add in choices:
            if any(e in common for e in itertools.combinations(add,2)):continue
            e=F|{(2*x,2*x+1) for x in add}
            found.setdefault(tuple(pack(e)),[i,list(add)])
            cnt+=1
        assert cnt>0
    return list(found),list(found.values())
def verify(rec):
    q=rec['quota']
    a,b=map(edges,[rec['near'],rec['far']])
    S=set(rec['joins']);M=rec['matching']
    assert S<=set(range(128)) and len(S)==len(rec['joins'])
    assert len(S)+len(M)==128
    assert all(tuple(e)in a&b for e in M) and len(set(itertools.chain(*M)))==2*len(M)
    E=a|{(128+x,128+y)for x,y in b}|{(x,x+128)for x in S}
    assert len(E)==rec['size']==598+len(S)
    cols=lambda E,n:[sum(y-x==1<<i for x,y in E) for i in range(n)]
    assert cols(a,7)==q+[51] and cols(b,7)==[85-x for x in q]+[37]
    assert cols(E,8)==[85]*6+[88,len(S)]
    h=[0]*5
    for x in range(256):
        for d,j in itertools.combinations([1<<i for i in range(8)if not x>>i&1],2):
            h[sum(e in E for e in [(x,x+d),(x,x+j),(x+d,x+d+j),(x+j,x+d+j)])]+=1
    assert h[4]==0 and sum(h)==1792
    return h
def run(k,tmp,raw):
    q={4:[38,40,41,41,42,44],6:[38,40,41,42,42,43]}[k]
    a,orig=near(raw)
    F=json.loads(gzip.decompress((P.parents[1]/'phase84/spectrum/exact.json.gz').read_bytes()))[str(k)]
    b=[[x+(y<<32)for x,y in zip(r[:6],r[6:])]+[v] for r,vs in F for v in vs]
    assert all([z.bit_count() for z in x]==q+[51] for x in a)
    inp=' '.join(map(str,[k,len(a),len(b),*itertools.chain(*a,*b)])).encode()
    count,slow,m,i,d,t,x=map(int,subprocess.check_output([tmp/'opt'],input=inp).split())
    p=list(range(7))
    j=2 if k==4 else 3
    if t:p[j],p[j+1]=p[j+1],p[j]
    A,B=edges(a[i]),orient(edges(b[d]),p,x)
    S,M=independent(A&B,7,0)
    assert len(M)==m and len(S)==128-m
    rec=dict(quota=q,near=list(a[i]),far=pack(B),joins=sorted(S),matching=M,size=598+len(S),
             winner=[*orig[i],d,t,x],cores=len(raw)//56,near_count=len(a),far_count=len(b),
             trials=count,augment_searches=slow,core_sha256=hashlib.sha256(raw).hexdigest())
    rec['square_histogram']=verify(rec)
    print(k,rec['size'],len(a),count,slow,flush=True)
    return rec
def cpu():
    t=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+t.ru_utime+t.ru_stime
def main():
    if not __debug__:raise RuntimeError()
    cli=argparse.ArgumentParser()
    cli.add_argument('--record',action='store_true')
    cli.add_argument('--search',action='store_true')
    o=cli.parse_args();tic=cpu()
    out=P/'witness.json'
    if o.record or o.search:
        with tempfile.TemporaryDirectory()as t:
            tmp=Path(t)
            src=(P.parents[1]/'phase87/other3/finish.cpp').read_text().split('bool greedy')[0]+(P.parents[1]/'phase87/positive/opt.cpp').read_text().replace('swap(p[1],p[2])','swap(p[k==4?2:3],p[k==4?3:4])')
            subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',tmp/'opt'],input=src.encode(),check=True)
            done={}
            for k,n in [(4,64),(6,64)]:
                f=P/f'sample{k}.gz'
                raw=gzip.decompress(f.read_bytes())
                assert len(raw)==56*n
                done[str(k)]=run(k,tmp,raw)
            if o.record:out.write_text(json.dumps(dict(checked=done,cpu_s=cpu()-tic),indent=1)+'\n')
            else:assert done==json.loads(out.read_bytes())['checked']
    data=json.loads(out.read_bytes())['checked']
    assert set(data)=={'4','6'}
    for k,v in data.items():
        assert v['quota']=={'4':[38,40,41,41,42,44],'6':[38,40,41,42,42,43]}[k]
        assert verify(v)==v['square_histogram']
        print(k,v['size'],v['square_histogram'])
    print('CPU',cpu()-tic)
if __name__=='__main__':main()

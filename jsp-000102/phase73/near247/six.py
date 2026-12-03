"""Check the only possible six-hole spectra accompanying a minimum of 36."""
from survey import *
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
def masks():
    rows=read(D/'36.json.gz')['checked']['rows']
    assert {s for s in get(132) if 25 in s}=={(21,21,21,21,23,25)}
    seen={};masks={};pos={};maps=[]
    for h,_,q,*v in rows:
        assert q==36
        parts=[sum(1<<x for x in range(32)if h>>(x*2+b)&1) for b in (0,1)]
        h=min(parts,key=int.bit_count);assert h.bit_count()==6
        if h not in seen:
            rep=h;masks[rep]=set();pos[rep]=set()
            pts=[i for i in range(32)if h>>i&1]
            for p in itertools.permutations(range(5)):
                perm=[sum((x>>i&1)<<j for i,j in enumerate(p))for x in pts]
                for t in range(32):
                    u=sum(1<<(x^t)for x in perm)
                    if u not in seen:seen[u]=rep,p,t
        rep,p,t=seen[h]
        def transform(h):
            return sum(1<<sum(((x^t)>>i&1)<<d for d,i in enumerate(p))for x in range(32)if h>>x&1)
        assert transform(h)==rep
        maps.append([rep,transform(max(parts,key=int.bit_count)),*(v[i]for i in p)])
        for j in range(5):
            a=tuple(v[i]-21-2*int(i==j)for i in p)
            if max(a)>22:continue
            (pos if sorted(a)==[20,20,20,22,22]else masks)[rep].add(a)
    return {k:v|pos[k] for k,v in masks.items()},maps
def instance(h,v):
    n=0;slots={};c=[];loss=[[]for _ in range(5)]
    for d in range(5):
        for x in range(32):
            y=x^2**d
            if x>y:continue
            n+=2
            a,b=n-1,n
            slots[x,y]=a;slots[x+32,y+32]=b
            if h>>x&1 or h>>y&1:loss[d].extend([-a,-b])
            else:
                n+=1;c.extend([[-a,-b],[a,b,n]]);loss[d].append(n)
    for i,j in itertools.combinations(range(5),2):
        for x in range(64):
            if x&(2**i|2**j):continue
            u,vv,z=x+2**i,x+2**j,x+2**i+2**j
            c.append([-slots[s]for s in ((x,u),(x,vv),(u,z),(vv,z))])
    q=sorted(t for t in v if all(x<=len(b)for x,b in zip(t,loss)))
    selectors=list(range(n+1,n+1+len(q)));n+=len(q);c.append(selectors)
    for i,l in enumerate(loss):
        for val in sorted({a[i] for a in q}):
            cn=CardEnc.atmost(l,len(l)-val,top_id=n,encoding=EncType.seqcounter);n=max(n,cn.nv)+1
            c.extend([[-n]+cl for cl in cn.clauses])
            c.extend([[-s,n]for s,a in zip(selectors,q) if a[i]==val])
    return n,c,slots
def pack(sel,v,h):
    a=[0]*5+[0xffffffff^h]
    for (x,y),s in v.items():
        if s not in sel:continue
        d=(y-x).bit_length()-1
        a[d]|=1<<((x%2**d)+((x>>(d+1))<<d))
    assert sum(t.bit_count()for t in a)==130
    return a
def board(w,h,z,old):
    n,c,v=instance(h,z)
    if not old:
        words=[]
        with Solver(name='cadical195',bootstrap_with=c)as s:
            while s.solve():
                values=s.get_model()
                chosen=[i for i in v.values()if values[i-1]>0]
                assert len(chosen)==104
                words.append(hex(sum(1<<i for i in chosen)))
                s.add_clause([-i for i in chosen])
    else:words=old['words']
    rows=[]
    for word in words:
        b=int(word,16)
        chosen=[i for i in v.values()if b>>i&1]
        assert len(chosen)==104
        c.append([-i for i in chosen])
        rows.append(pack(set(chosen),v,h))
    if not old:
        with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
            assert not s.solve()
            drat='\n'.join(s.get_proof())+'\n'
    else:drat=old['drat']
    cnf=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,v))+' 0\n' for v in c)).encode()
    (w/'f').write_bytes(cnf);(w/'d').write_text(drat)
    test=subprocess.check_output([w/'chk',w/'f',w/'d','-C'])
    assert b's VERIFIED'in test
    result=dict(words=words,drat=drat,cnf=sha(cnf))
    if old:assert result==old
    print(h,len(rows),flush=True)
    return result,rows
def main(o):
    t=cpu();g,b=masks()
    path=D/'six.json.gz'
    prev=read(path)if not o else {}
    rec={}
    payload=[]
    def put(rs):
        payload.append(str(len(rs)))
        payload.extend(' '.join(map(str,x))for x in rs)
    with tempfile.TemporaryDirectory()as tmp:
        w=Path(tmp)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',w/'chk'],check=True,capture_output=True)
        A=[]
        for h,z in g.items():
            rec[str(h)],lst=board(w,h,z,prev.get('proofs',{}).get(str(h)))
            A.extend(lst)
        put(A);put([r[:6]for r in read(J/'phase64/census/atlas132.json.gz')['graphs']if 25 in [v.bit_count()for v in r[:6]]]);put(b)
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'pair.cpp','-o',w/'solve'],check=True)
        r=subprocess.check_output([w/'solve'],input=('\n'.join(payload)+'\n').encode(),timeout=25)
        rows=[list(map(int,v.split()))for v in r.splitlines()]
        assert len(rows)==len(b)
        cs=collections.Counter(tuple(sorted(q[2:]))for q,x in zip(b,rows)if x[1])
        print(len(A),sum(z[0]for z in rows),sum(z[1]for z in rows),cs,cpu()-t)
    out=dict(proofs=rec,checked=dict(rows=rows,maps=b),cpu_s=round(cpu()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if o:path.write_bytes(gzip.compress(json.dumps(out).encode(),compresslevel=4,mtime=0))
    assert read(path)['checked']==out['checked']
if __name__=='__main__':main('--record'in sys.argv)



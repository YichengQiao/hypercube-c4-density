"""Check contiguous blocks and reproduce every depth-48 query."""
from roll import *
def family(m):
    return (HERE,(18,20)) if m==5 else (HERE/'pair',range(18,35,2))
def summary(m):
    ds,aa=family(m);data=[];retries=[]
    phy=json.loads((ds/'physical.json').read_text())['checked']
    for a in aa:
        g=json.loads((ds/f'geo{a}.json').read_bytes())
        z=json.load(gzip.open(ds/f'check{a}.gz'))
        parts,tail=z['checked']
        total=g['checked'][2][-1];assert total==phy[str(a)][0]
        s=[0]*6
        for k,n,q,last in parts:
            assert s[0]==k and n==min(B,total-k)
            assert 0<=q[0]<=n and [[i-k,ms]for i,w,ms,nd,rem in last]==q[3]
            for i,w,ms,nd,rem in last:
                assert k<=i<k+n and len(set(w))==len(w)==15 and not rem
                assert len(set(ms))==len(ms)>0 and nd>0
                retries.append([a,i,w,ms,nd])
            for j,x in enumerate([n,*q[:3],sum(len(v[2])for v in last),sum(v[3]for v in last)]):s[j]+=x
        assert s[0]==total and not tail
        data.append([a,s,g['cpu'],z['cpu']])
    return data,retries
def rerun(t,m):
    ds,aa=family(m)
    data,retries=summary(m)
    raw=''.join(' '.join(map(str,w))+'\n'for a,i,w,ms,nd in retries).encode()
    aa=sp.check_output([t/'reference','roles'],input=raw)
    bb=sp.check_output([t/'switch','roles'],input=raw)
    assert aa==bb
    lines=[]
    for j,(line,(a,i,w,ms,nd))in enumerate(zip(aa.splitlines(),retries,strict=True)):
        u,k,*v=map(int,line.split());assert u==j and v[:15]==w and k==len(v)-15
        assert set(ms)<=set(v[15:])
        lines.append(' '.join(map(str,[j,len(ms),*w,*ms]))+'\n')
    b=''.join(lines).encode();r=sp.check_output([t/'field','1','48'],input=b)
    for j,(l,(a,i,w,ms,nd))in enumerate(zip(r.splitlines(),retries,strict=True)):
        assert list(map(int,l.split()))==[j,len(ms),nd]
    print('deep',m,len(lines),flush=True)
    return [len(lines),digest(aa),digest(b),digest(r)]
def check(t):
    st=geo.cpu();prepare(t)
    out=[control(t)[0],rerun(t,5),rerun(t,7)]
    f=HERE/'audit.json';q=dict(checked=out,cpu=geo.cpu()-st)
    if '--record'in sys.argv:f.write_text(json.dumps(q,indent=1))
    else:assert out==json.loads(f.read_bytes())['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as tmp:check(Path(tmp))

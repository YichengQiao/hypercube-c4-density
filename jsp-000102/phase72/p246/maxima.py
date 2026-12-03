"""Disjunctive-quota inclusion maxima with a terminal DRAT per complete group."""
from decide import *
def blockers(c):
    return [sum(1<<(-s-1)for s in cl)for cl in c if all(-384<=s<0 for s in cl)]
def excluded(w,geo):
    missing=((1<<384)-1)^w;off=0
    for k in geo:
        z=k&missing
        assert z
        if not z&(z-1):off|=z
    return missing^off
def extend(w,geo):
    while True:
        new=excluded(w,geo)
        if not new:return w
        w|=new&-new
def deny(w):
    res=[];v=((1<<384)-1)^w
    while v:
        x=v&-v
        res.append(x.bit_length())
        v-=x
    return res
def sample(p,i,h,q,o,old=None):
    n,c,_=formula(h,q,246);geo=blockers(c)
    start=cpu();words=[];done=False
    if old is not None:
        words=[int(x,16)for x in old['words']];done=old['complete']
    else:
        with Solver(name='cadical195',bootstrap_with=c)as s:
            while len(words)<o.limit and cpu()-start<o.per:
                s.conf_budget(o.conf);st=s.solve_limited()
                if st is None:break
                if not st:done=True;break
                w=sum(2**(k-1)for k in s.get_model()if 0<k<=384)
                w=extend(w,geo)
                s.add_clause(deny(w));words.append(w)
    for w in words:
        assert excluded(w,geo)==0
        qs=[(w&b).bit_count()for b in cols]
        assert any(all(x<=y for x,y in zip(qt,qs))for qt in q)
    assert len(set(words))==len(words)
    ck=dict(id=i,words=list(map(hex,words)),complete=done)
    if done:
        c.extend(deny(w)for w in words)
        b=wire(n,c)
        with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
            s.conf_budget(100000);state=s.solve_limited()
            if state is False:
                proof=('\n'.join(s.get_proof())+'\n').encode()
                verify(p,b,proof);ck.update(sha=digest(b),trace=digest(proof),bytes=len(proof))
            else:ck['complete']=False
    if old is not None:assert old==ck
    return ck
def main(o):
    t=cpu();src=groups(False);records=[]
    file=D/(o.name+'.json.gz')
    if o.record:ids=[r[0]for r in read(o.input+'.json.gz')['records']if r[1]=='+'][::o.stride]
    else:old=read(file.name);ids=[v['id']for v in old]
    with tempfile.TemporaryDirectory()as d:
        p=Path(d);checker(p)
        for i in ids:
            if o.record and cpu()-t>o.budget:break
            ck=sample(p,i,*src[i],o,None if o.record else old[len(records)])
            records.append(ck)
            print(i,ck['complete'],Counter(int(w,16).bit_count()for w in ck['words']),round(cpu()-t,2),flush=True)
    if o.record:file.write_bytes(gzip.compress(json.dumps(dict(checked=records,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
    else:assert records==old
    print(len(records),sum(s['complete']for s in records),cpu()-t)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('name');p.add_argument('--input',default='pilot')
    p.add_argument('--record',action='store_true');p.add_argument('--limit',type=int,default=2000)
    p.add_argument('--conf',type=int,default=10000);p.add_argument('--budget',type=int,default=25)
    p.add_argument('--stride',type=int,default=1);p.add_argument('--per',type=float,default=0.4)
    main(p.parse_args())

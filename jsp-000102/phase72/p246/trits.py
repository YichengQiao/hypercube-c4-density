"""Trit downset cover of exact near graphs, with one static DRAT per completed group."""
from maxima import *
tone=int('55'*48,16)
def trit(w):return (w&tone)+((w>>1)&tone)
def setup(h,q):
    n,c,v=formula(h,q,246)
    high={}
    for i,(x,y)in enumerate(bonds[::2]):
        if (h>>x|h>>y)&1:
            n+=1;high[i]=n
            c.extend([[-n,2*i+1],[-n,2*i+2]])
    return n,c,high
def deny_trit(high,word):
    cl=[]
    for i in range(192):
        v=(word>>(2*i))&3
        if not v:cl.extend([2*i+1,2*i+2])
        if v==1 and i in high:cl.append(high[i])
    return cl
def single(p,i,h,q,o,old=None):
    n,c,high=setup(h,q);geo=blockers(c)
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
                s.add_clause(deny_trit(high,trit(w)));words.append(w)
    for w in words:
        assert excluded(w,geo)==0
        qs=[(w&b).bit_count()for b in cols]
        assert any(all(x<=y for x,y in zip(qt,qs))for qt in q)
    assert len(set(map(trit,words)))==len(words)
    ck=dict(id=i,words=list(map(hex,words)),complete=done)
    if done:
        c.extend(deny_trit(high,trit(w))for w in words)
        b=wire(n,c)
        with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
            s.conf_budget(500000);state=s.solve_limited()
            if state is False:
                proof=('\n'.join(s.get_proof())+'\n').encode()
                verify(p,b,proof);ck.update(sha=digest(b),trace=digest(proof),bytes=len(proof))
            else:ck['complete']=False
    if old is not None:assert old==ck
    return ck
def main(o):
    t=cpu();src=groups(False);records=[]
    file=D/(o.name+'.json.gz')
    if o.record:
        ids=[r[0]for r in read(o.input+'.json.gz')['records']if r[1]=='+'][::o.stride]
        taken=set()
        for f in o.prior:
            taken.update(z['id']for z in read(f+'.json.gz')if z['complete'])
        ids=[i for i in ids if i not in taken and (not o.ids or i in o.ids)]
    else:old=read(file.name);ids=[v['id']for v in old]
    with tempfile.TemporaryDirectory()as d:
        p=Path(d);checker(p)
        for i in ids:
            if o.record and cpu()-t>o.budget:break
            ck=single(p,i,*src[i],o,None if o.record else old[len(records)])
            records.append(ck)
            if len(records)%25==0 or not ck['complete'] or o.input=='pilot':
                print(i,ck['complete'],Counter(int(w,16).bit_count()for w in ck['words']),round(cpu()-t,2),flush=True)
    if o.record:file.write_bytes(gzip.compress(json.dumps(dict(checked=records,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
    else:assert records==old
    print(len(records),sum(s['complete']for s in records),sum(len(s['words'])for s in records),cpu()-t)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('name');p.add_argument('--input',default='full')
    p.add_argument('--record',action='store_true');p.add_argument('--limit',type=int,default=1000)
    p.add_argument('--conf',type=int,default=20000);p.add_argument('--budget',type=int,default=100)
    p.add_argument('--stride',type=int,default=1);p.add_argument('--per',type=float,default=0.5)
    p.add_argument('--prior',nargs='*',default=[])
    p.add_argument('--ids',type=int,nargs='*');main(p.parse_args())

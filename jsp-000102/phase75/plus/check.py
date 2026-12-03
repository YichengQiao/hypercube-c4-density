"""Check the small diagnostic proofs by reverse unit propagation. No SAT dependency."""
from nonparallel import *
from collections import defaultdict
def check(k):
    rows=list(clauses(k));size=max(abs(x)for a in rows for x in a)
    dim='p cnf %s %s\n'%(size,len(rows))+''.join(' '.join(map(str,r))+' 0\n'for r in rows)
    sha=lambda b:hashlib.sha256(b).hexdigest()
    proof=gzip.decompress((D/f'p{k}.gz').read_bytes())
    index=defaultdict(list);units=[]
    def add(c):
        assert len(set(map(abs,c)))==len(c)
        if len(c)==1:units.append(c[0])
        else:
            for v in c:index[v].append(c)
    for c in rows:
        assert c;add(c)
    def rup(c):
        assume=units+[-v for v in c];known=set()
        while assume:
            v=assume.pop()
            if v in known:continue
            if -v in known:return True
            known.add(v)
            for d in index[-v]:
                one=0
                for x in d:
                    if -x in known:continue
                    if one or x in known:break
                    one=x
                else:
                    if not one:return True
                    assume.append(one)
        return False
    n=0;done=False
    for line in proof.splitlines():
        if line.startswith(b'd'):continue
        assert not done
        c=list(map(int,line.split()))
        assert c.pop()==0 and 0 not in c and rup(c)
        add(c);done=not c;n+=1
    assert done
    return dict(n=size,m=len(rows),additions=n,cnf=sha(dim.encode()),proof=sha(proof))
if __name__=='__main__':
    now=time.process_time()
    data=[check(i)for i in range(4)]
    p=D/'proofs.json'
    if '--record'in sys.argv:p.write_text(json.dumps(dict(checked=data,cpu_s=time.process_time()-now),indent=2)+'\n')
    assert json.loads(p.read_text())['checked']==data
    print(data)



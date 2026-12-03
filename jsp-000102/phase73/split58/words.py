from pathlib import Path
import gzip,hashlib,itertools,sys,json,tempfile,subprocess
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path[:0]=[str(J/'phase63/nextfaces'),str(D.parent/'near246')]
from slots import formula,dimacs,check
from test13 import Solver,checker,verify,cpu,digest,Counter
def single(m,p,old):
    n,c,edges=formula(m,101);aux={}
    for i,(a,b)in enumerate(edges):
        if (m>>a|m>>b)&1:
            n+=1;aux[i]=n;c.extend([[-n,i+1],[-n,i+81]])
    def block(w):
        return sum(([i+1,i+81] if not z else ([aux[i]]if z==1 and i in aux else [])for i,z in enumerate(w)),[])
    def trit(w):
        g=[(w>>(80*k))%(1<<80)for k in (0,1)]
        check(g,m,101)
        return tuple(sum(t>>i&1 for t in g)for i in range(80))
    vals=[]
    if old is None:
        with Solver(name='cadical195',bootstrap_with=c)as s:
            while s.solve():
                x=sum(1<<(k-1)for k in s.get_model()if 0<k<=160)
                assert x.bit_count()==101
                w=trit(x);s.add_clause(block(w));vals.append(hex(x));assert len(vals)<3000
    else:vals=old['parents']
    pairs=[trit(int(u,16))for u in vals];assert len(set(pairs))==len(pairs)
    profile=Counter(tuple(sorted(sum(v for v,(a,b)in zip(w,edges)if b-a==1<<j)for j in range(5)))for w in pairs)
    c.extend(block(w)for w in pairs)
    with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
        assert s.solve()is False
        proof=('\n'.join(s.get_proof())+'\n').encode()
    doc=dimacs(n,c)
    verify(p,doc,proof)
    r=dict(id=m,parents=vals,cnf=digest(doc),drat=digest(proof),bytes=len(proof))
    print(hex(m),len(vals),profile,flush=True)
    return r
def run(save):
    t=cpu();dest=D/'words.json.gz'
    charts=[int(q['mask'],16)for q in json.loads((J/'phase68/cuts/parity.json').read_bytes())['checked']]
    old=[None]*7 if save else json.loads(gzip.decompress(dest.read_bytes()))['checked']
    assert len(charts)==len(old)==7
    with tempfile.TemporaryDirectory()as tmp:
        p=Path(tmp);checker(p)
        out=[single(m,p,v)for m,v in zip(charts,old)]
    if save:dest.write_bytes(gzip.compress(json.dumps(dict(checked=out,cpu_s=cpu()-t)).encode(),mtime=0))
    else:assert out==old
    print('cpu',cpu()-t)
if __name__=='__main__':run('--record'in sys.argv)

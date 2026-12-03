from scan71 import *
from terminal import encode as model
def physical(m,h,q):
    e=[];i=0
    for x in range(64):
        for b in [1,2,4,8,16,32]:
            if x&b:continue
            for z in [0,64]:
                if m>>i&1:e.append((x+z,x+z+b))
                i+=1
    e+=[(x,x+64)for x in range(64)if not(h>>x&1)]
    assert [sum(x^y==1<<d for x,y in e)for d in range(7)]==q+[52]
    s=set(e);assert len(s)==298
    for x,y in e:
        for d in range(7):
            b=1<<d
            if b<=y-x or x&b:continue
            assert not {(x+b,y+b),(x,x+b),(y,y+b)}<=s
    return e
def cases(p):
    rows=read(D/f'scan{p}.json.gz')['checked']['rows']
    ids=read(D/f'classes{p}.json.gz')['checked']['reps']
    return [(i,*rows[i][:2],rows[i][2:])for i in ids]
def block(row):return [(-i if row>>(i-1)&1 else i)for i in range(1,385)]
def allmodels(n,c):
    from pysat.solvers import Solver
    models=[]
    with Solver(name='cadical195',bootstrap_with=c)as sol:
        while True:
            sol.conf_budget(100000);ans=sol.solve_limited()
            if ans is False:break
            assert ans and len(models)<10000
            m=sum(1<<(i-1)for i in sol.get_model()if 0<i<=384)
            models.append(hex(m));sol.add_clause(block(m))
    return models
def loadrows(p):
    files=[D/f'models{p}.json.gz'] if p==39 else [D/f'models{p}-{b:02}.json.gz'for b in range(8)]
    return [r for f in files for r in read(f)['checked']]
def run(p,record):
    assert p in (39,41)
    clock=cpu();fp=D/f'models{p}.json.gz'
    if not record:old=loadrows(p)
    out=[]
    complete=0;blockstart=clock
    with tempfile.TemporaryDirectory()as td:
        wd=Path(td)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',wd/'verify'],capture_output=True,check=True)
        for j,(id,k,h,q)in enumerate(cases(p)):
            n,c=model(h,q)
            ms=allmodels(n,c)if record else old[j]['models']
            for w in ms:
                m=int(w,16);physical(m,h,q)
                c.append(block(m))
            raw=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in c)).encode()
            if record:
                from pysat.solvers import Solver
                with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as sol:
                    sol.conf_budget(100000);assert sol.solve_limited() is False
                    proof='\n'.join(sol.get_proof())+'\n'
            else:proof=old[j]['proof']
            (wd/'a').write_bytes(raw);(wd/'b').write_text(proof)
            cresult=subprocess.run([wd/'verify','a','b','-C'],cwd=wd,capture_output=True,check=True)
            assert b's VERIFIED'in cresult.stdout
            out.append(dict(id=id,k=k,h=hex(h),q=q,models=ms,sha=sha(raw),proof=proof))
            complete+=len(ms)
            if p==41 and (j%100==99 or j==786):
                verify(D/f'models{p}-{j//100:02}.json.gz',out,cpu()-blockstart,record)
                print(j+1,round(cpu()-clock,3),flush=True)
                blockstart=cpu();out=[]
    print(p,j+1,complete,round(cpu()-clock,3))
    if p==39:verify(fp,out,cpu()-clock,record)
    else:assert not out
if __name__=='__main__':run(int(sys.argv[1]),'--record'in sys.argv)



"""Recover a concrete graph from a legal chamber quadruple."""
from pathlib import Path
import json,sys,time
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase85/q5'))
from neighbors import graph
sys.path.insert(0,str(D.parents[1]/'phase56/decision-a'))
import model
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
def reconstruct(z):
    e,cols,f=model.cube(8); cs=[[-i for i in r]for r in f]
    far=graph()[z['idx']]
    open=[[],[],[]]
    for i,(x,y)in enumerate(e,1):
        a=(x^y).bit_length()-1
        if a==7:open[2].append(i);continue
        if x>=128:
            b=x%128;k=64*a+b%2**a+(b//2**(a+1))*2**a
            take=far>>k&1
        elif a<2:open[a].append(i);continue
        else:
            u=x//4;v=y//4
            if u.bit_count()&1:u,v=v,u
            take=z['cells'][16*(x%4)+u%16]>>(v%16)&1
        cs.append([i if take else -i])
    n=len(e)
    for ls,r in zip(open,[38,40,z['target']]):
        s=CardEnc.equals(ls,bound=r,top_id=n,encoding=EncType.cardnetwrk)
        cs+=s.clauses;n=s.nv
    st=time.process_time()
    with Solver(name='cadical195',bootstrap_with=cs)as sol:
        sol.conf_budget(480000)
        ok=sol.solve_limited()
        print('recover',ok,time.process_time()-st)
        if ok is not True:return
        S=set(sol.get_model())
    E=[list(x)for i,x in enumerate(e,1)if i in S]
    assert len(E)==598+z['target']
    assert [sum(i in S for i in c)for c in cols]==[85]*6+[88,z['target']]
    sys.path.insert(0,str(D.parents[2]/'verification'))
    from verify import audit
    result=audit(E,8,len(E));assert result['accepted'];print(result)
    (D/f'{len(E)}.edges').write_text(''.join('%d %d\n'%tuple(t)for t in E))
if __name__=='__main__':reconstruct(json.loads(Path(sys.argv[1]).read_text()))

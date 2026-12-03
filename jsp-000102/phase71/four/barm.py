from models import *
from itertools import product
def bind():
    slots=[];pos=0
    for x in range(64):
        for d in range(6):
            if x>>d&1:continue
            for i in (0,1):
                pos+=1
                if x>=32:slots.append((pos,80*i+16*d+(x%32)%(1<<d)+((x%32)>>(d+1))*(1<<d)))
    assert len(slots)==len({b for a,b in slots})==160
    return slots
SLOTS=bind()
def blockB(m):return [(-v if m>>j&1 else v)for v,j in SLOTS]
def explore(H,q):
    from pysat.solvers import Solver
    n,c=model(H,q);found=[]
    with Solver(name='cadical195',bootstrap_with=c)as sol:
        while True:
            sol.conf_budget(200000);flag=sol.solve_limited()
            if flag is False:break
            assert flag is True
            v=sol.get_model()[:384]
            m=sum(1<<j for i,j in SLOTS if v[i-1]>0)
            found.append(hex(m));sol.add_clause(blockB(m))
            assert len(found)<5000
    return found
def run(start,count):
    inp=cases(40);total=cpu()
    for s in range(start,start+count):
        file=D/f'B{s:02}.json.gz'
        t=cpu();out=[]
        for i,k,h,q in inp[s*100:(s+1)*100]:
            ms=explore(h,q);out.append([i,ms])
        print(s,len(out),sum(len(r)for _,r in out),round(cpu()-t,3),round(cpu()-total,3),flush=True)
        verify(file,out,cpu()-t,'--record'in sys.argv)
if __name__=='__main__':run(*map(int,sys.argv[1:3]))

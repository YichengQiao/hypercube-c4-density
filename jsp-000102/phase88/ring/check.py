"""Geometric relaxation of every four-parallel board."""
import itertools
def square(e,t):
    x,d=divmod(e,8);assert d!=t
    u=x&~(1<<t)
    return {8*(x^(1<<t))+d,8*u+t,8*(u+(1<<d))+t}
J=range(1,5)
K=range(5,8)
E={8*x+d for x,d in itertools.product(range(256),range(8)) if x>>d&1==0}
A={8*2**j for j in J}
P=set.union(*(square(8*2**j,j)for j in J))
T=set.union(*(square(0,j)for j in K))
B={(j,t):square(8*2**j,t)for j in J for t in K}
U=set.union(*B.values())
nb={e:set.union(*(square(e,t) for t in range(8) if e%8!=t))for e in E}
assert all(len(nb[e]&T)==1 for e in U)
for v in (3,5):
    def mm(e):
        return 3-sum(x in(2,v)for x in [e//8,e//8+2**(e%8)])
    possible=[]
    for e in E-A-P-T:
        c=int(0 in nb[e])+sum(min(mm(8*2**j)-1,sum(not B[j,t].isdisjoint(nb[e]) for t in K))for j in J)
        if c>=mm(e):possible.append(e)
    assert not possible
    print('checked normalized case',v)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    import subprocess,tempfile,sys
    from pathlib import Path
    D=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'ring'
        subprocess.run(['g++','-O3','-std=c++20',D/'search.cpp','-o',exe],check=True)
        subprocess.run([exe],check=True)
    subprocess.run([sys.executable,'-B',D/'witness.py'],check=True)

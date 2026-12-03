"""Retain just one arm, and check an actual 298-edge positive shore."""
from prove import *
def physical(row,on):
    g=[]
    for d in range(5):
        for i,x in enumerate(u for u in range(32)if not u>>d&1):
            for z in (0,1):
                if 32*d+2*i+1+z in on:g.append((x+32*z,x+32*z+(1<<d)))
                if row[12+5*z+d]>>i&1:g.append((64+x+32*z,64+x+32*z+(1<<d)))
    for x in range(32):
        if x+161 not in on:g.append((x,x+32))
        if not row[0]>>x&1:g.append((64+x,96+x))
        for z in (0,1):
            if 4*x+193+z in on:g.append((x+32*z,64+x+32*z))
    assert len(g)==len(set(g))==298
    assert all(0<=x<y<128 and (x^y).bit_count()==1 for x,y in g)
    def free(s):
        for x in range(128):
            bits=[1<<d for d in range(7)if not (x>>d)&1]
            for a,b in itertools.combinations(bits,2):
                if {(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)}<=s:return False
        return True
    assert free(set(g)) and not free(set(g)|{(0,1),(0,2),(1,3),(2,3)})
    return sorted(map(list,g))
def run():
    start=cpu();row=inputs()['triples'][5];n,c=model(row,one=True)
    fp=D/'control.json'
    if '--record' in sys.argv:
        from pysat.solvers import Solver
        with Solver(name='glucose4',bootstrap_with=c)as s:
            assert s.solve();on={i for i in s.get_model() if i>0}
    else:on=set(json.loads(fp.read_bytes())['checked']['positive'])
    assert all(any((abs(x)in on)==(x>0)for x in t)for t in c)
    graph=physical(row,on)
    ck=dict(row=5,cnf=sha(dimacs(n,c)),positive=sorted(on),edges=graph)
    secs=round(cpu()-start,3)
    if '--record' in sys.argv:fp.write_bytes(packed(dict(checked=ck,cpu_s=secs))+b'\n')
    else:assert json.loads(fp.read_bytes())['checked']==ck
    print('single arm',len(graph),secs)
if __name__=='__main__':run()

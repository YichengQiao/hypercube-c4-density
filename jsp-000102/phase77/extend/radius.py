"""Integer bounds on distance from the weighted shore."""
from pathlib import Path
import json,sys,time,itertools
D=Path(__file__).resolve().parent
B=1000000
axes=[1<<d for d in range(7)]
E=[(x,x|d) for d in axes for x in range(128) if not x&d]
inp=bytes.fromhex((D/'source.txt').read_text().split()[-1])
T=[i for i,x in enumerate(inp) if x&128]
H={k for k,(x,y) in enumerate(E) if inp[x]&(x^y)}
assert H=={k for k,(x,y) in enumerate(E) if inp[y]&(x^y)}
def cells(d):
    for ids in itertools.combinations(axes,d):
        for z in range(128):
            if z&sum(ids):continue
            v=[x for x in range(128) if x&~sum(ids)==z]
            yield v,[i for i,(x,y) in enumerate(E) if x&~sum(ids)==y&~sum(ids)==z]
def system():
    for i in sorted(H):
        x,y=E[i]
        yield [i,448+x,448+y],2
    for v,q in cells(2):
        assert not set(q)<=H
        yield q,3
    yield list(range(576)),-385
def lp(rows,c):
    sys.path.insert(0,str(D.parents[1]/"phase33/transfer/.solver"))
    import highspy as hp
    s=hp.Highs();s.setOptionValue('output_flag',False);s.setOptionValue('threads',1)
    n=len(c);s.addVars(n,[0.]*n,[1.]*n);s.changeColsCost(n,list(range(n)),c)
    for v,b in rows:s.addRow(-hp.kHighsInf,b,len(v),v,[1 if b>=0 else -1]*len(v))
    s.run()
    return [[i,round(-y*B)] for i,y in enumerate(s.getSolution().row_dual) if round(-y*B)>0]
def checked(rows,c,P):
    loads=[x*B for x in c]
    low=86*B
    for i,y in P:
        assert type(y)==int and y>=0 and 0<=i<len(rows)
        v,b=rows[i];low-=y*b
        for a in v:loads[a]+=y if b>=0 else -y
    low+=sum(min(0,x) for x in loads)
    return low
def main(create=False):
    start=time.process_time()
    assert len(T)==86 and len(H)==298
    rows=list(system())
    c=[0]*448+[-1 if i in T else 1 for i in range(128)]
    f=D/'radius.json'
    if create:P=lp(rows,c)
    else:P=json.loads(f.read_text())['prices']
    low=checked(rows,c,P)
    print(dict(lower=low,B=B,distance=(low+B-1)//B,rows=len(rows),prices=len(P),cpu_seconds=time.process_time()-start))
    if create:f.write_text(json.dumps(dict(lower=low,prices=P,separation_cpu=time.process_time()-start),separators=(',',':')))
    else: assert low==json.loads(f.read_text())['lower']
if __name__=='__main__':
    if not __debug__:raise RuntimeError('do not run with -O')
    main('--build'in sys.argv)

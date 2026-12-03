"""Read-only reconstruction of the nine-crossing terminal."""
import argparse,tempfile
import ledger as L
from ledger import D,gzip,json,geo,Path,sp,os
import nine,fast,byte,planner,last

def read():
    ids,seq=L.read()
    m=json.loads((D/'marks.json').read_bytes())['checked']
    assert m[0]==ids and m[1]==216632 and m[3][2]==0 and m[4]==[]
    stages=json.loads((D/'last.json').read_bytes())['checked']
    for cfg,rows,end in stages:
        assert [i for i,a in rows]==ids
        assert [i for i,a in rows if not L.good(cfg,a)]==end
        print('last',len(ids),len(end))
        ids=end
    assert not ids
    return stages

def end(t,exe):
    W=nine.load()
    for cfg,rows,ids in read():
        ok=[(i,a)for i,a in rows if L.good(cfg,a)]
        b=''.join('17 '+' '.join(map(str,W[i][1]))+' 0\n'for i,a in ok).encode()
        env=dict(os.environ,FIRST_FIT='1',TWEAK=str(cfg[3]))
        v=sp.check_output([t/exe,*map(str,cfg[:3])],input=b,env=env)
        for (i,a),r in zip(ok,v.splitlines(),strict=True):
            assert list(map(int,r.split()))==a,(i,r,a)
    print('Final 110 confirmed',exe)

def main():
    if not __debug__:raise ValueError('Assertions required')
    assert 'CUBE48_EMIT_PLAN' not in os.environ
    p=argparse.ArgumentParser()
    group=p.add_mutually_exclusive_group()
    for flag in ('--summary','--sample','--all','--scalar','--marks'):
        group.add_argument(flag,action='store_true')
    a=p.parse_args()
    read()
    if a.summary:return
    with tempfile.TemporaryDirectory() as d:
        t=Path(d)
        if a.marks:
            import marks
            marks.run(t)
            return
        if a.sample or a.scalar:
            fast.gap.make(t);nine.compile_scalar(t)
            if a.sample:nine.control(t)
            else:L.terminal_check(t,'scalar')
            end(t,'scalar')
        else:
            fast.build(t);byte.build_byte(t);planner.make_plan(t)
            if a.all:
                for k in range(len(nine.cfgs)):nine.run(t,k,'main')
                last.run(t)
            else:
                L.terminal_check(t,'quick')
                end(t,'quick')
if __name__=='__main__':
    st=geo.cpu();main();print('CPU',geo.cpu()-st)

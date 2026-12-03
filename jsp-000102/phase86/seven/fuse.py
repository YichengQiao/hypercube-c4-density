from sweep import *
def make(t):
    s=fast.edit((t/'byte.cpp').read_text(),'"plan.hpp"','"quickplan.hpp"')
    s=fast.edit(s,'if(half==delta){',(HERE/'pairs.inc').read_text()+'if(half==delta){')
    geo.cc(t,'fused',s)
def bench(t):
    from checkpoint import read
    q,cfg,rows,rest=read()
    W=load(sys.argv[2],7)
    for sel,c in [(rows[::171],cfg),(rows[::56],[95000,21,1,0])]:
        ids=[i for i,r in sel]
        a=run(t/'quick',W,ids,c)
        b=run(t/'fused',W,ids,c)
        assert a['checked']==b['checked']
if __name__=='__main__':
    t=Path(sys.argv[1]);make(t);bench(t)

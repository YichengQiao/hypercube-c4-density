"""Independent of the private-square and edit-role bounds."""
from ledger import *
def run(t,exe="quick"):
    st=geo.cpu();rows=load(); ids=read()[0];stages=[]
    for cfg in [[24000000,23,1,4],[24000000,21,1,2],[100000000,23,1,0],[160000000,24,1,4]]:
        if not ids:break
        b=''.join('17 '+' '.join(map(str,rows[i][1]))+' 0\n' for i in ids).encode()
        env=dict(os.environ,FIRST_FIT='1',TWEAK=str(cfg[3]))
        v=sp.check_output([t/exe,*map(str,cfg[:3])],input=b,env=env)
        data=[[i,[] if r==b'x' else list(map(int,r.split()))] for i,r in zip(ids,v.splitlines(),strict=True)]
        ids=[i for i,a in data if not good(cfg,a)]
        stages.append([cfg,data,ids])
        print(cfg,len(ids),geo.cpu()-st,flush=True)
    save("last",dict(checked=stages,cpu=geo.cpu()-st))
if __name__=='__main__':run(Path(sys.argv[1]))

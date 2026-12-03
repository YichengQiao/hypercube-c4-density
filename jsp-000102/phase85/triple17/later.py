"""Several alternative plans on the remaining charts."""
from gap import *
configs=[(1800000,20,3,4),(2000000,22,2,1),(2400000,22,0,0),(3000000,21,1,3)]
def run(t):
    st=cpu()
    w=(t/'reps').read_bytes().splitlines()
    v={i:ms for block in json.loads((D/'field0.json').read_bytes())['checked'][1] for i,*ms in block[-1]}
    cur=sorted(v);out=[]
    for cfg in configs:
        if not cur:break
        data=b''.join(b'17 '+w[i]+b' 0\n' for i in cur)
        b=sp.check_output([t/'pack',*map(str,cfg[:3])],input=data,env=dict(os.environ,TWEAK=str(cfg[3])))
        tail=[];nodes=0
        for i,r in zip(cur,b.splitlines(),strict=True):
            if r==b'x':tail.append(i);continue
            f=list(map(int,r.split()));assert len(f)==8 and f[1]<=cfg[1] and 0<=f[4]<=cfg[0]
            nodes+=f[4]
            if f[-2:]!=[0,1] or f[4]>=cfg[0]:tail.append(i)
        out.append([list(cfg),len(cur),nodes,sha(b),tail]);cur=tail
        print(len(cur),sum(len(v[i])for i in cur),cpu()-st,flush=True)
    rep("later",out,st)
if __name__=='__main__':run(Path(sys.argv[1]).resolve())

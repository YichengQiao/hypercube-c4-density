"""Fallback for the bounded spin searches."""
from gap import *
sys.path.insert(0,str(D.parent/'high17'))
import roles
def run(t,start,n,stage):
    st=cpu()
    w=(t/'reps').read_bytes()
    assert sha(w)==json.loads((D/'key.json').read_bytes())['checked'][1]
    w=w.splitlines(True)
    selected=ids(stage)[start:start+n]
    assert len(selected)==n
    out=[]
    for k in range(0,n,100):
        js=selected[k:k+100]
        p=roles.run([t/'mark'],b''.join(w[j]for j in js))
        N,K=map(int,p.stderr.split());assert N==len(js)
        b=p.stdout
        h,y=roles.step(t,24,b)
        tail=[]
        for row in y.splitlines():
            i,l,*v=map(int,row.split());idx=js[i]
            assert v[:17]==list(map(int,w[idx].split())) and len(v[17:])==l
            tail.append([idx,*v[17:]])
        out.append([start+k,N,K,sha(b),h,tail]);print(k,N,K,h[2],cpu()-st,flush=True)
    rep('field'+str(start),[selected,out],st)
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve()
    if sys.argv[2]=='make':roles.make(t)
    else:run(t,*map(int,sys.argv[2:5]))

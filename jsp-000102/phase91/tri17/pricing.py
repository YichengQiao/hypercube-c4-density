from pathlib import Path
T=Path(__file__).resolve().parent
R=T.parent/'radius'
import sys,hashlib
sys.path.insert(0,str(R))
from price import *
from discover import store
exec((R/'price.py').read_text().split('def batch')[0].replace('n>=19&&n<=33','n==17'))
def W(t):
    raw=(t/'reps').read_bytes()
    a=json.loads((T/'key.json').read_bytes())['checked']
    assert hashlib.sha256(raw).hexdigest()==a[1]
    return raw.splitlines()
def work(t,w,ids,cfg,scalar=False):
    table={j:list(map(int,w[j].split()))for j in ids}
    return run(t,table,ids,cfg,scalar)
def sample(t,w):
    ids=[len(w)*(2*i+1)//2400 for i in range(1200)]
    records=[]
    for cfg in [[20000,16,1,4],[45000,18,1,4],[90000,20,1,4],[95000,21,1,0]]:
        st=cpu();x=work(t,w,ids,cfg);dt=cpu()-st
        print(cfg,len(ids),len(x[2]),dt,dt*len(w)/len(ids),flush=True)
        records.append(dict(checked=x,cpu=dt))
    f=T/'sample.gz'
    if '--record' in sys.argv:store(f,records)
    else:assert all(a['checked']==b['checked']for a,b in zip(records,json.load(gzip.open(f)),strict=True))
if __name__=='__main__':
    t=Path(sys.argv[1]);opt=sys.argv[2]
    if opt=='prep':prep(t,'--scalar'in sys.argv)
    elif opt=='sample':sample(t,W(t))

from sample92 import *
sys.path.insert(0,str(J/'phase91/tri17'))
import pricing as pr
def makeprice(t,scalar=False):
    src=(J/'phase91/radius/price.py').read_text().split('def batch')[0]
    src=src.replace('n>=19&&n<=33','n==16').replace('pool.size()==59','pool.size()==52')
    src=src.replace('file.write_text(s);','file.write_text(replace(s,"int answer=0;","int answer=3;"));')
    env={};exec(src,env);env['prep'](t,scalar)
def words(t):
    w=[]
    sys.path.insert(0,str(J/'phase83'))
    from audit83 import build
    inc,side,axes=build()
    for n,a,k,attempt,cut,out,h in json.loads((D/'prefix.json').read_bytes())['checked']:
        raw=(t/f'p{n}-{a}').read_bytes()
        assert hashlib.sha256(raw).hexdigest()==h
        for l in raw.splitlines():
            W=list(map(int,l.split()[1:]));v=0
            assert len(set(W))==16 and all(e%8!=7 for e in W)
            for e in W:v^=inc[e]
            assert v.bit_count()==52 and (v&axes[7]).bit_count()==4 and sum((v&x).bit_count()<4 for x in axes)<=1
            w.append(W)
    return w
def run(t,record):
    st=cpu();makeprice(t);w=words(t)
    ids=list(range(len(w)));rec=[]
    for cfg in ([120000,19,1,4],[540000,21,1,4],[2500000,23,1,0]):
        x=pr.run(t,w,ids,cfg);rec.append(x);ids=x[-1];print(len(ids),cpu()-st,flush=True)
    p=D/'zero.gz'
    if record:pr.store(p,dict(checked=rec,cpu=cpu()-st))
    else:assert json.load(pr.gzip.open(p))['checked']==rec
if __name__=='__main__':run(Path(sys.argv[1]),'--record'in sys.argv)

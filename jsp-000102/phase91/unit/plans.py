from pathlib import Path
import sys,json,gzip,tempfile
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'radius'))
s=(P.parent/'radius/price.py').read_text().split("if __name__")[0].replace("n>=19&&n<=33","n==17")
exec(s)
Q=P/'plans.gz'
def main(t):
    st=cpu();prep(t)
    W=json.load(gzip.open(P/'words.gz'))['checked']['words']
    ids=list(range(len(W)))
    out=[]
    if '--record'in sys.argv:
        for i,r in enumerate(json.loads((D/'cost.json').read_bytes())['rounds']):
            cfg=r[0]
            _,rows,ids=run(t,W,ids,cfg)
            out.append([cfg,[[j,u] for j,u in rows if fuse.good(cfg,u)]])
            print(i,len(ids),cpu()-st,flush=True)
            if len(ids)==0 or (len(ids)>1200 and i>=2) or cpu()-st>180:break
        Q.write_bytes(gzip.compress(json.dumps(dict(checked=[out,ids],cpu=cpu()-st)).encode(),mtime=0))
    else:
        out,left=json.load(gzip.open(Q))['checked'];seen=set(left)
        for cfg,r in out:
            if not r:continue
            _,rows,todo=run(t,W,[i for i,u in r],cfg)
            assert not todo and r==rows
            for j,x in r:assert j not in seen;seen.add(j)
        assert seen==set(ids)
        print('remaining',len(left))
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    with tempfile.TemporaryDirectory()as td:main(Path(td))

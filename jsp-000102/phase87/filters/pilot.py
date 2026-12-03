"""Evaluate the reproducible nested sample and quantify each filtering stage."""
from small import *
def pilot(t):
    st=geo.cpu();mk(t);fieldmake(t)
    vals=json.load(gzip.open(P/'sample.gz'));out={};cost={}
    for a,(n,r,trace,b)in vals.items():
        b=b.encode()
        x=sp.check_output([t/'switch'],input=b)
        rows=[list(map(int,l.split()))for l in x.splitlines()]
        assert len(rows)==trace[-1]and all(u>=v>=w>=0 for u,v,w in rows)
        table=[[sum(y>0 for y in col),sum(col)]for col in zip(*rows)]
        q,last,c=process(t,b)
        assert q[:2]==table[-1]
        out[a]=[n,r,trace,digest(b),digest(x),table,q,last];cost[a]=c
        print(a,table,q[2],len(last),geo.cpu()-st,flush=True)
    f=P/'pilot.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=out,cost=cost,cpu=geo.cpu()-st),indent=1))
    else:assert out==json.loads(f.read_text())['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as tmp:pilot(Path(tmp))

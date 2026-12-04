"""Single crossing defect at distance 15 and 59 defects."""
from pathlib import Path
import sys,itertools,json,gzip
D=Path(__file__).resolve().parent;J=D.parents[1];V=J/'phase85/unit'
def work(t):
    t.mkdir(exist_ok=True)
    (t/'layer.cpp').write_text((V/'layer.cpp').read_text().replace('d-25','d-26').replace('d<=26','d<=28'))
    src=(V/'geo.py').read_text().replace("'57'","'59'").replace("'114'","'118'").replace("D/'layer.cpp'","t/'layer.cpp'").replace('[26,28,30]', '[28,30,32]').replace('56-d','58-d').replace('d<=26','d<=28')
    env=dict(__file__=str(D/'geo.py'),__name__='lib')
    exec(src,env);env['work'](t,'--record'in sys.argv)
def solve(t,bin):
    sys.path.insert(0,str(D.parent/'zero'))
    import setup
    if not (bin/'roles14').is_file():setup.build(bin)
    st=setup.cpu();z={}
    for name,(n,d,k)in json.loads((D/'geo.json').read_bytes())['data'].items():
        raw=(t/name).read_bytes()
        assert setup.sha(raw)==d and raw.count(b'\n')==n
        w=raw.splitlines(True)
        q=[setup.roll.body(bin,w[i:i+8192],i)for i in range(0,n,8192)]
        z[name]=q
        assert not any(r[-1]for p in q for r in p[-1])
        print(n,sum(p[2][1]for p in q),sum(len(p[-1])for p in q))
    p=D/'check.gz'
    if '--record'in sys.argv:p.write_bytes(gzip.compress(json.dumps(dict(checked=z,cpu=setup.cpu()-st)).encode(),mtime=0))
    else:assert z==json.load(gzip.open(p))['checked']
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    t=Path(sys.argv[1]);work(t);solve(t,Path(sys.argv[2])if len(sys.argv)>2 and sys.argv[2]!='--record'else t)

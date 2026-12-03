"""Increase the depth only for surviving projected masks."""
from bank import *
def tails(t):
    st=cpu()
    rows=[r for f in sorted(D.glob('iso*.json'))
          for r in json.loads(f.read_bytes())['checked'][-1]]
    raw=''.join(r+'\n'for r in rows).encode()
    y=sp.check_output([t/'fld14','1','48'],input=raw)
    v=[list(map(int,l.split()))for l in y.splitlines()]
    for row,ver in zip(rows,v,strict=True):
        assert list(map(int,row.split()[:2]))==ver[:2] and len(ver)==3
    rep(D/'tails.json',dict(checked=[sha(raw),sha(y),v],cpu=cpu()-st))
if __name__=='__main__':tails(Path(sys.argv[1]).resolve())

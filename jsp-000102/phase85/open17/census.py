from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'high17'))
from coverage import catalogues,mid,groups,pack,json,gzip,cpu
import hashlib
def work(t):
    start=cpu()
    rows=[z for z in groups(17)if z[0]in (5,7)]
    if '--resume'not in sys.argv:catalogues(t,rows)
    import inspect
    exec(inspect.getsource(mid.one).replace('timeout=120','timeout=350'),vars(mid))
    mid.groups=lambda _:rows
    for v in (7,5):
        mid.trial(t,[v])
        q=pack(t,[z for z in rows if z[0]==v])
        out=json.dumps(q).encode()
        (t/f'{v}.gz').write_bytes(gzip.compress(out,compresslevel=1,mtime=0))
        data=dict(size=len(out),sha=hashlib.sha256(out).hexdigest(),rows=len(q['rows']),classes=len(q['words']))
        p=HERE/f'{v}.json'
        if '--record'in sys.argv:p.write_text(json.dumps(dict(checked=data,cpu=cpu()-start),indent=2)+'\n')
        else:assert json.loads(p.read_text())['checked']==data
        start=cpu()
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok='--resume'in sys.argv)
    work(t)

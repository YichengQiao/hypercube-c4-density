from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'seven'))
from sweep import P,gzip,json,run,geo,build,tempfile
def words(path):
    read=lambda f:json.load(gzip.open(P/f))['checked']
    j=lambda f:json.loads((P/'triple17'/f).read_bytes())['checked']
    u=read('one/words.gz')['words']
    a=read('arms/tri.gz')['words']['17']
    raw=(path/'reps').read_bytes()
    assert geo.sha(raw)==j('key.json')[1]
    full=raw.splitlines()
    q=j('gap1-0.json')[-1]
    v=[list(map(int,full[k].split()))for k in q]
    assert [len(u),len(a),len(q)]==[2070,95,862]
    return u+a+v
plans=[[42000,19,1,4],[120000,21,1,0],[260000,21,1,3],[380000,22,3,2],[1200000,22,1,4],[1900000,23,2,3]]
def main(w,t):
    exe=build(t,'quick')
    rows=list(range(len(w)))
    trace=[]
    for cfg in plans:
        if not rows:break
        val=run(exe,w,rows,cfg)
        rows=val['checked'][-1]
        print(cfg,len(rows),val['cpu'],flush=True)
        trace.append(val)
    f=D/'sweep.gz'
    out=dict(words=geo.sha(str(w).encode()),checked=[r['checked']for r in trace],cpu=sum(r['cpu']for r in trace))
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
    else:assert all(json.load(gzip.open(f))[k]==out[k]for k in ('checked','words'))
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as t:main(words(Path(sys.argv[1])),Path(t))

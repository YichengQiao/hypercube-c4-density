"""Regenerate all roles requiring the final physical propagation."""
from geometry import *
import argparse
sys.path.insert(0,str(P.parents[1]/'phase80/connected'))
import field
def recover(d):
    t=cpu();field.make(d);cc(P.parents[1]/'phase80/connected/mark.cpp',d/'mark')
    W=gzip.decompress((P/'words.gz').read_bytes()).splitlines(keepends=True)
    q=json.loads((P/'checked.json').read_bytes())['checked']
    rows=[]
    for b in q['batches']:
        if not b['18']['labels']:continue
        i=b['start'];raw=b''.join(W[i:i+b['words']])
        assert sha(raw)==b['input']
        marks=run([d/'mark'],raw).stdout
        assert sha(marks)==b['mark']
        for k in (6,18,30):
            result=run([d/'field',1,k],marks).stdout
            assert sha(result)==b[str(k)]['digest']
            out=[]
            for a,z in zip(marks.splitlines(),result.splitlines(),strict=True):
                x=a.split();y=z.split()
                assert x[:2]==y[:2]
                if k==30:
                    assert not y[3:]
                    for m in x[17:]:rows.append([i+int(x[0]),int(m)])
                if y[3:]:out.append(b' '.join([x[0],str(len(y)-3).encode(),*x[2:17],*y[3:]])+b'\n')
            marks=b''.join(out)
        print(i,cpu()-t,flush=True)
    return dict(checked=rows,cpu=cpu()-t)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    with tempfile.TemporaryDirectory()as td:q=recover(Path(td))
    f=P/'tail.json'
    if '--record' in sys.argv:f.write_text(json.dumps(q,indent=2)+'\n')
    assert json.loads(f.read_bytes())['checked']==q['checked']
    print(q)

"""Audit alternate matching ledgers. Regenerate via alternative.py."""
from alternative import *
import argparse
def run(o):
    def get(f):return json.loads((P/(f+'.json')).read_bytes())['checked']
    aggregate=[0,0,0];n=0
    group=get('group')
    assert group['source']==get('keep1')['sha']
    for i in range(5):
        r=get(f'far{i}')
        assert r['group']==group['group'] and r['raw']==group['source']
        assert h(engine())==r['source'] and h(gpu().encode())==r['cuda']
        assert r['gap']==10 and r['q'][-1]==37 and sum(r['q'])==247
        text,sz=mkbank(tuple(r['q']))
        assert h(text)==r['bank'] and sz==r['mass']
        dest=P/f'far{i}.gz'
        if o.record:
            raw=(o.work/f'out{i}').read_bytes()
            assert h(raw)==r['output']
            dest.write_bytes(gzip.compress(raw,mtime=0))
        raw=gzip.decompress(dest.read_bytes())
        assert h(raw)==r['output']
        v=[list(map(int,s.split())) for s in raw.splitlines()]
        assert all(j==k and a>=b>=c>=0 for j,(k,a,b,c)in enumerate(v))
        assert [x for x in v if x[-1]]==r['bad']
        assert len(v)==r['count'] and [sum(x[j]for x in v)for j in (1,2,3)]==r['sums']
        n+=len(v);aggregate=[a+b for a,b in zip(aggregate,r['sums'])]
    assert n==group['audit'][0]
    print(n,aggregate)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--work',type=Path);p.add_argument('--record',action='store_true')
    run(p.parse_args())

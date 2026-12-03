"""Read-only mass and physical-stream check. Optional staged full regeneration."""
from prisms import *
import argparse, struct, tempfile,importlib.util
cases=[(t,k)for k in [0,2,7] for t in (100,101)] +[(102,0),(103,0),(104,0)]
def ck(n):
    f=here/(n+'.json')
    return json.loads(f.read_bytes()if f.exists()else gzip.decompress((here/(n+'.json.gz')).read_bytes()))['checked']
def hist(t):
    if t==103:
        h=json.loads((root/'phase74/near129/atlas.json').read_bytes())['checked']['hist']
        return {tuple(map(int,k.split('-'))):n for k,n in h.items()}
    a=ck('bank1'if t==104 else str(t)+'bank')['rows']
    q={tuple(r[:5]):r[5]+r[7]for r in a}
    wt={tuple(r[:5]):r[6]+r[8]for r in a}
    if t!=102:
        s=ck('survey1'if t==104 else str(t)+'survey')['rows']
        assert wt=={tuple(r[:5]):r[5]for r in s[1:]}
        assert sum(wt.values())==s[0][-1]
    else:
        lower=json.loads((root/'phase74/marked128/coresfull.json').read_text())['checked']['rows']
        assert all(r in lower for r in a)
    return q
def moved(t,graphs):
    vol=Counter()
    mark={100:24,101:24,102:25,103:25,104:26}[t]
    for r in graphs:
        p=sorted(x.bit_count()for x in r[:6])
        if mark not in p:continue
        b=p.count(mark);p.remove(mark)
        vol[tuple(p)]+=b*r[6]
    for k,n in vol.items():
        div=6*len(set(it.permutations(k)));assert n%div==0
        vol[k]=n//div
    return vol
def terminal(t,k,d):
    n=ck(f'n{t}-{k}-1')
    raw=gzip.decompress((here/f'n{t}-{k}.bin.gz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==n['sha']
    assert len(raw)==56*sum(n['counts'][6:])
    (d/f'n{t}-{k}-1').write_bytes(raw)
    if not raw:return [0]*6
    w=ck(f'o{t}-{k}')
    if 'forest'in w:
        raw=sp.check_output([d/'grow'],input=raw)
        assert hashlib.sha256(raw).hexdigest()==w['forest'][0]
    f=d/'physical-data';f.write_bytes(raw)
    q=quota()[k][1:]+[38]
    v=list(map(int,sp.check_output([d/'physical',f,*map(str,q),str(5+(t>=102))]).split()))
    assert w['physical']==v
    a=w['totals'];assert not w['left'] and a[-1]==0 and a[-3]>=a[-2]
    far=json.loads((root/'phase82/forty/ledger.json').read_bytes())['spectra'][k]['far']
    assert a[0]==2*v[0]*sum(r[2]+r[3]for r in far)
    return [sum(n['counts'][6:]),*v,*a[-3:]]
def summary(d):
    q=quota()
    assert [k for k,v in enumerate(q) if all(x%2==0 for x in v)]==[0,2,7]
    b=[r[:6]for r in upper(100) if any(z.bit_count()==25 for z in r[:6])]
    assert b and all(sorted(x.bit_count()for x in r)==[21,21,21,21,23,25]for r in b)
    a130=[]
    for n in range(18,22):
        a130.extend(r for r in struct.iter_unpack('<8I',gzip.decompress((root/f'phase73/atlas/u{n}.gz').read_bytes()))if max(z.bit_count()for z in r[:6])>=25)
    rows=[]
    for t,k in cases:
        m=moved(t,upper(t)if t<103 else a130)
        a=hist(t)
        pairs=sum(c*n for s,c in a.items()for r,n in m.items()for p in set(it.permutations(r))
                  if sorted(x+y for x,y in zip(p,s))==q[k][1:])
        st=ck(f'n{t}-{k}-1')['counts'];assert st[2]==pairs and st[2]>=st[3]>=st[4]>=st[5]>=sum(st[6:])
        rows.append([t,k,pairs,*terminal(t,k,d)])
    return rows
def run(p,*args):sp.run([sys.executable,'-B',here/p,*map(str,args)],check=True)
def main(d,full,far,sample):
    run('opposite.py',d,'prep')
    z=summary(d)
    assert z==json.loads((here/'ledger.json').read_bytes())
    print(z,flush=True)
    if full:
        run('five.py',d,'prep')
        for t in [100,101,102]:
            if t!=102:run('prisms.py',d,t)
            run('prisms.py',d,t,'--bank')
        for args in [[],['--bank']]:run('last.py',d,1,*args)
        for t,k in cases:
            if t<=102:run('five.py',d,t,k,1)
            elif t==103:run('hard.py',d)
            else:run('hard.py',d,'--last')
    if full or far or sample:
        b=d/'engine';b.mkdir()
        spec=importlib.util.spec_from_file_location('extra',root/'phase80/extra/replay.py')
        m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);m.prep(b)
        if sample:run('sample.py',d,b)
        if full or far:
            for t,k in cases:run('opposite.py',d,b,t,k)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true')
    p.add_argument('--far',action='store_true')
    p.add_argument('--sample',action='store_true')
    o=p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:main(Path(tmp),o.full,o.far,o.sample)

"""Validate placement masses, compressed streams, physical boards and receipts."""
from cross import *
import tempfile,importlib.util
cases=[(t,k)for k in (8,9)for t in (99,100)]
def get(name):
    f=here/(name+'.json')
    return json.loads(f.read_bytes() if f.exists() else gzip.decompress((here/(name+'.json.gz')).read_bytes()))['checked']
def ledger(d):
    allq=json.loads((root/'phase81/q4/ledger.json').read_bytes())['pending']
    assert [k for k,q in enumerate(allq) if q[1]>40]==[8,9]
    rows=[]
    for t,k in cases:
        a=get(f'{t}bank')['rows'];assert len(a)==1
        r=a[0];assert r[:5]==lower(t)
        n,z=r[5]+r[7],r[6]+r[8]
        nrow=get(f'n{t}-{k}-1'); c=nrow['counts']
        assert n>0 and c[2]==c[3] and c[3]>=c[4]>=c[5]>=sum(c[6:])
        if t==99:
            assert c[0]==n and c[2]==n*sum(mass(t,k).values())
        else:
            opts={tuple(sorted([*u,23])) for u in mass(t,k)}
            high=sum(v.count(23)for r in data(t)if (v:=tuple(sorted(w.bit_count()for w in r[:6])))in opts)
            assert high==c[0] and c[1]==n and c[2]==z*high
        raw=gzip.decompress((here/f'n{t}-{k}.bin.gz').read_bytes())
        assert hashlib.sha256(raw).hexdigest()==nrow['sha']and len(raw)==56*sum(c[6:])
        (d/f'n{t}-{k}-1').write_bytes(raw)
        expanded=sp.check_output([d/'grow'],input=raw)
        far=get(f'o{t}-{k}');f=d/'physical-data';f.write_bytes(expanded)
        assert cores.seal(f)==far['forest'][0]
        q=spec(k)[1:]+[38]
        v=list(map(int,sp.check_output([d/'physical',f,*map(str,q),'4']).split()))
        assert v==far['physical']
        o=far['totals'];m=sum(x+y for _,_,x,y in label(k)['far'])
        assert o[0]==2*v[0]*m and o[-3]>=o[-2]>=o[-1]==0 and not far['left']
        rows.append([k,t,c[2],sum(c[6:]),*v,*o[-3:]])
    return rows
def call(name,*args):
    sp.run([sys.executable,'-B',here/name,*map(str,args)],check=True)
def main(d,full,far):
    opposite.build(d)
    rows=ledger(d);print(rows)
    assert rows==json.loads((here/'ledger.json').read_bytes())
    if full:
        for t in [99,100]:call('prism.py',d,t,'--bank')
        call('pair.py',d,'prep')
        for t,k in cases:call('pair.py',d,t,k,1)
    if full or far:
        b=d/'engine';b.mkdir()
        m=importlib.util.spec_from_file_location('extra',root/'phase80/extra/replay.py')
        aux=importlib.util.module_from_spec(m);m.loader.exec_module(aux);aux.prep(b)
        for t,k in cases:call('cross.py',d,b,t,k)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    with tempfile.TemporaryDirectory()as tmp:main(Path(tmp),'--full'in sys.argv,'--far'in sys.argv)

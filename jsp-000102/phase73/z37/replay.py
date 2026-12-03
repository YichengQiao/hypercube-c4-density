"""Audit saved coverage, or run --full to regenerate every tested row."""
from split import *
from low import low
def summary():
    s=lambda name:json.loads((D/name).read_text())['checked']
    expect={}
    for k in range(3):
        b=json.loads(gzip.decompress((D/f'core1-{k}-{0 if k==1 else 37}.json.gz').read_bytes()))['checked']
        rows=b['records'];assert [v[0]for v in rows]==list(range(209))
        assert all(v[1]>=v[2]>=v[3]>=0 and v[4]>=v[2]for v in rows)
        expect[k]=sum(v[4]for v in rows)
    x,y=[s(f'large{i}.json')for i in (0,1)]
    assert x['cases']==y['cases']==expect[1] and x['pairhash']==y['pairhash'] and x['totals'][:2]==y['totals'][:2] and x['insha']==y['insha']
    a,b=set(x['missing']),set(y['missing'])
    assert len(a)==116 and len(b)==138 and len(a|b)==154
    expect[3]=90146;expect[4]=26254
    for i in (0,2,3,4):
        v=s(f'joined{i}.json')
        assert expect[i]==v['tested'] and v['totals'][2]==0 and not v['missing']
    print('stored counts',expect)
def main(o):
    t=cpu();low();summary()
    if not o.full:return
    gpu=['--ptx',o.ptx.resolve()]if o.ptx else []
    if o.ptx:
        for name,h in json.loads((D/'joined0.json').read_text())['ptx'].items():
            assert digest((o.ptx/name).read_bytes())==h
    with tempfile.TemporaryDirectory()as tmp:
        work=Path(tmp)
        def run(f,*args):subprocess.run([sys.executable,'-B',D/f'{f}.py','--work',work,*args],check=True)
        for k in range(3):
            run('core','--minimum',('0' if k==1 else '37'),'--kind',str(k),'--export',work/f'stream{k}')
        run('join37',*gpu,'--kinds','2','0','--seconds',str(o.seconds))
        for k in (0,1):run('large',*gpu,'--which',str(k),'--seconds',str(o.seconds))
        run('refine');run('refine','--other')
        run('join37',*gpu,'--kinds','3','4','--seconds',str(o.seconds))
    print('total CPU',cpu()-t)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--ptx',type=Path)
    p.add_argument('--full',action='store_true')
    p.add_argument('--seconds',type=int,default=3600)
    main(p.parse_args())

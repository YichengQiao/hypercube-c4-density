"""Independent physical placement audit. Supply the primary scratch directory."""
from geo import *
import tempfile
def check(t,root):
    start=cpu()
    cc(P/'reverse.cpp',t/'other')
    src=(J/'phase82/mid/key.cpp').read_text().split('int main()')[0]
    (t/'key.hpp').write_text(src.replace('==55','==57').replace(',55>',',57>').replace('../radius/geometry.hpp','../../phase82/radius/geometry.hpp'))
    (t/'check.cpp').write_text((P/'audit.cpp').read_text())
    cc(t/'check.cpp',t/'compare')
    cc(J/'phase81/axis/upper.cpp',t/'upper')
    cc(J/'phase81/five/small.cpp',t/'small')
    value=json.loads((P/'geo.json').read_bytes())
    trace={};final=(root/'all.txt').read_bytes().splitlines()
    rawall=set()
    for name,(k,h,_)in value['data'].items():
        b=(root/name).read_bytes()
        assert sha(b)==h and b.count(b'\n')==k
        rawall.update(b.splitlines())
    assert set(final)<=rawall
    del rawall
    with (t/'in').open('wb')as f:
        for z,n,a,m,b in rows():
            name=f'w{z}_{n}_{a}'
            src=sp.check_output([t/('small' if m==6 else 'upper'),str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
            res=sp.check_output([t/'other',str(z),str(m),str(52-b)],input=src)
            assert res.count(b'\n')==value['counts'][name][2]
            f.write(res);trace[name]=sha(res)
            if res:print(name,len(res),cpu()-start,flush=True)
    with(t/'in').open('rb')as f:
        ans=list(map(int,sp.check_output([t/'compare',root/'all.txt'],stdin=f).split()))
    m=0
    for block in json.loads((P/'field.json').read_bytes())['rows']:
        assert m==block['start']
        assert sha(b'\n'.join(final[m:m+block['words']])+b'\n')==block['hashes'][0]
        assert [(x,len(ms))for x,*ms in block['tail']]==[(x,n)for x,n,_ in block.get('deep',[])]
        m+=block['words']
    assert m==len(final)==ans[0]
    return dict(checked=dict(rows=trace,summary=ans),cpu=cpu()-start)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    with tempfile.TemporaryDirectory()as td:q=check(Path(td),Path(sys.argv[1]))
    f=P/'audit.json'
    if '--record'in sys.argv:f.write_text(json.dumps(q,indent=1)+'\n')
    else:assert q['checked']==json.loads(f.read_bytes())['checked']
    print(q['checked']['summary'],q['cpu'])

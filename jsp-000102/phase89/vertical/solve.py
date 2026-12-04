from geo import *
from hashlib import sha256
sys.path.insert(0,str(J/'phase80/connected'))
import field
def check(f,ans,t0):
    rep=dict(checked=ans,cpu=cpu()-t0)
    print(f,rep['cpu'],flush=True)
    if '--record'in sys.argv:f.write_text(json.dumps(rep,indent=1)+'\n')
    else:assert json.loads(f.read_text())['checked']==ans
def assemble(t,label):
    start=cpu();words=set()
    for n in {'large':['34','35','36','24','25','26'],'14':['14'],'15':['15'],'16':['16'],'17':['17']}[label]:
        q=json.loads((D/f'geo{n}.json').read_bytes())['checked']
        for name,(info,h,k)in q.items():
            s=(t/name).read_bytes()
            assert info[-1]==s.count(b'\n')and g.sha(s)==k
            words.update(s.splitlines())
    raw=b'\n'.join(sorted(words))+b'\n';del words
    source=(J/'phase81/five/gauge.cpp').read_text().replace('53','57').replace('106','114')
    (t/('gauge'+label+'.cpp')).write_text(source)
    g.cc(t/('gauge'+label+'.cpp'),t/('gauge'+label))
    p=sp.run([t/('gauge'+label)],input=raw,check=True,capture_output=True)
    nums=list(map(int,p.stderr.split()))
    assert nums[0]==nums[1]==raw.count(b'\n')and nums[-1]==p.stdout.count(b'\n')
    (t/(label+'.txt')).write_bytes(p.stdout);print(label,nums,flush=True)
    check(D/(label+'.json'),[nums,g.sha(p.stdout)],start)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    assemble(Path(sys.argv[1]),sys.argv[2])

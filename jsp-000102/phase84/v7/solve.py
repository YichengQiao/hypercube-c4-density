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
    for n in {'large':['35','36','25','26'],'single':['15','16','17']}[label]:
        q=json.loads((D/f'geo{n}.json').read_bytes())['checked']
        for name,(info,h,k)in q.items():
            s=(t/name).read_bytes()
            assert info[-1]==s.count(b'\n')and g.sha(s)==k
            words.update(s.splitlines())
    raw=b'\n'.join(sorted(words))+b'\n';del words
    source=(J/'phase81/five/gauge.cpp').read_text().replace('53','55').replace('106','110')
    (t/'gauge.cpp').write_text(source)
    g.cc(t/'gauge.cpp',t/'gauge')
    p=sp.run([t/'gauge'],input=raw,check=True,capture_output=True)
    nums=list(map(int,p.stderr.split()))
    assert nums[0]==nums[1]==raw.count(b'\n')and nums[-1]==p.stdout.count(b'\n')
    (t/(label+'.txt')).write_bytes(p.stdout);print(label,nums,flush=True)
    check(D/(label+'.json'),[nums,g.sha(p.stdout)],start)
def density(t,base,offset,limit):
    st=cpu()
    def cc(t,k,s):
        (t/(k+'.cpp')).write_text(s)
        g.cc(t/(k+'.cpp'),t/k)
    if base=='single':
        import acc
        field.src=acc.table(field.src)
    env=dict(globals(),cc=cc,B=J/'phase80',replace=str.replace)
    src=(J/'phase83/pair/density.py').read_text()
    src=src[src.index('def go'):src.index('if __name__')]
    src=src.replace("B/'connected/mark.cpp'","J/'phase83/nested/low.cpp'")
    exec(src,env)
    res=env['go'](t,base,base+'.txt',offset,limit)
    check(D/(base+'-'+str(offset)+'.json'),res,st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve();label=sys.argv[2]
    if 'join'in sys.argv:assemble(t,label)
    else:density(t,label,*map(int,sys.argv[3:5]))

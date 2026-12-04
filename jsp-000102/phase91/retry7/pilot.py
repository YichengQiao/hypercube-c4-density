"""Diagnostic comparison on the ten base-6 arrays with the most complete placements."""
from retry import *
def trial(d):
 t=cpu();p=setup(d);h,r=engine.prepare_input(p,[6])
 q=[a for f in Z.glob('batch*.gz')for a in json.load(gzip.open(f))['checked']['rows']]
 assert all(row[-1]==0 for row in q)
 ix=[a[0]for a in sorted(q,key=lambda a:(-a[1],a[0]))[:10]]
 base=worker()
 s=base.decode()
 for a,b in [
    ('struct Case{',(Z/'pack.inc').read_text()+'\nstruct Case{'),
    ('if(!complete(far,link))','if(discard(ch,far,slack))return false;\n       if(!complete(far,link))'),
    (' cerr<<"time "',' cerr<<"cuts "<<entered<<" "<<horizontal<<" "<<packed<<endl;\n cerr<<"time "'),
 ]:
    assert s.count(a)==1
    s=s.replace(a,b)
 ctx=old.measure.__globals__.copy()
 exec(inspect.getsource(old.measure).replace('2350<<20','1480<<20'),ctx)
 out=[];tm=[]
 for src in (base,s.encode()):
    old.compile(d,src)
    z=ctx['measure'](d,h,r,ix,300000000,45,6)
    assert z['checked']['rc']==0 and all(row[-1]==0 for row in z['checked']['rows'])
    z['checked']['source_sha256']=digest(src)
    out.append(z['checked']);tm.append(z['setup_search_cpu'])
 assert [x[:2]for x in out[0]['rows']]==[x[:2]for x in out[1]['rows']]
 print(out[1]['bank'][-1])
 f=Z/'pilot.json'
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=out,cpu=cpu()-t,times=tm),indent=2)+'\n')
 else:assert out==json.loads(f.read_text())['checked']
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as tmp:trial(Path(tmp))

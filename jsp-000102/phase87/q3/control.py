from verify import *
def run(d,work):
    st=prep.cpu()
    m,b,c,L=load(d);P=pairs(work,m)
    observed=[]
    for binary,files in [
        (focus.source,['g02-002','g02-003','g04-000']),
        (turbo.source,['g26-000','g28-000'])]:
        s=binary();old.compile(d,s)
        for name in files:
            z=json.load(gzip.open(HERE/(name+'.json.gz')))
            v,h,r=choose(d,m,b,c,L,z['info']['group'],P)
            assert z['checked']['source_sha256']!=sh(s)
            x=old.measure(d,h,r,z['ids'],z['checked']['limit'],120,name)
            x['checked']['source_sha256']=z['checked']['source_sha256']
            assert x['checked']==z['checked']
            observed.append([name,sh(s),len(z['ids'])])
    return dict(checked=observed,cpu=prep.cpu()-st)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    with tempfile.TemporaryDirectory()as t:
        d=work=Path(t)
        if '--dir' in sys.argv:work=Path(sys.argv[sys.argv.index('--dir')+1])
        else:make(d)
        z=run(d,work)
        print(z,flush=True)
        path=HERE/'control.json'
        if '--record'in sys.argv:path.write_text(json.dumps(z,indent=1)+'\n')
        else:assert z['checked']==json.loads(path.read_text())['checked']

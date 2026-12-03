from finish import *
import subprocess as sp
def setup(t):
    sys.path.insert(0,str(P.parent/'phase82/high'))
    # Load price.py under a distinct module name.
    import importlib.util
    src=P.parent/'phase82/high/price.py'
    spec=importlib.util.spec_from_file_location('worker',src)
    price=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(price)
    cc=price.cc
    price.cc=lambda *x:None
    price.build(t)
    for k,changes in [('field',[('defects==55','defects==57'),('if(mask!=seen)return false;',''),('|| zmax<9 ',' ')]),
                     ('mark',[('if(n>=1)','if(n>=0)'),('if(r<5','if(r<1'),('if(ok)kept','kept')])]:
        path=t/(k+'.cpp')
        s=path.read_text()
        for a,b in changes:
            assert a in s,a
            s=s.replace(a,b)
        path.write_text(s);cc(path,t/k)
    return price
def word(path):
    w=words(path)
    r=json.load(gzip.open(D/'best.gz'))['checked'][-1][-1]
    return [w[i]for i in r]
def main(t,w):
    st=geo.cpu();price=setup(t)
    a=''.join(' '.join(map(str,x))+'\n'for x in w).encode()
    raw=sp.run([t/'mark'],input=a,check=True,capture_output=True)
    print(raw.stderr,flush=True)
    s=raw.stdout
    trace=[]
    for d in (0,10,22):
        v,s=price.step(t,d,s)
        trace.append(v)
        print(trace[-1],geo.cpu()-st,flush=True)
    dat=dict(checked=[geo.sha(a),geo.sha(raw.stdout),trace,s.decode()],cpu=geo.cpu()-st)
    f=D/'weak.gz'
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dat).encode(),mtime=0))
    else:assert json.load(gzip.open(f))['checked']==dat['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as t:main(Path(t),word(Path(sys.argv[1])))

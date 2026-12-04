from pathlib import Path
import sys,importlib.util,gzip,json,resource,itertools,hashlib
D=Path(__file__).resolve().parent
def module(path):
    a=importlib.util.spec_from_file_location('helper'+path.stem,path)
    b=importlib.util.module_from_spec(a);a.loader.exec_module(b);return b
g=module(D/'geo.py');v=module(D.parent/'vertical/density.py')
def write(name,checked,start):
    f=D/(name+'.gz')
    seconds=g.cpu()-start
    q=dict(checked=checked,cpu=seconds,peak_kib=resource.getrusage(-1).ru_maxrss)
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(q).encode(),mtime=0))
    else:assert json.load(gzip.open(f))['checked']==checked
    print(name,seconds,flush=True)
def prep(t):
    t.mkdir(exist_ok=True,parents=True)
    g.make(t)
    u=t/'density';u.mkdir(exist_ok=True);v.prep(u)
def limits(t):
    L=module(D.parent/'pair11/limits.py')
    assert [r[-1]for r in L.table(t)]==[[0,0,0,1,3,7],[0,0,0,0,1,3,8],[0,0,0,1,2,4,9]]
    for n,c in ((5,7),(6,9)):
        for j in range(c+1,n*(n-1)//2+1):
            assert not g.sp.check_output([t/'upper',str(n),str(j)],stderr=g.sp.DEVNULL)
def geom(t,n):
    st=g.cpu();out=[]
    for b in range(max(0,46-6*n),{5:30,6:28,7:22}[n]+1,2):
        q,sec=g.sample(t,n,b,10**10,False);out.append(q)
    write('geo'+str(n),out,st)
def density(t,n):
    st=g.cpu();out=[]
    for q in json.load(gzip.open(D/f'geo{n}.gz'))['checked']:
        b=q['b'];count=q['counts'][-1];sha=hashlib.sha256();parts=[]
        with (t/f'w{n}-{b}').open('rb')as f:
            for i in range(0,count,8192):
                r=list(itertools.islice(f,8192));sha.update(b''.join(r))
                assert len(r)==min(count-i,8192)
                parts.append(v.roll.body(t/'density',r,i))
            assert not f.read() and sha.hexdigest()==q['output']
        out.append([b,parts])
        print(n,b,count,sum(len(l[-1])for p in parts for l in p[-1]),round(g.cpu()-st,3),flush=True)
    write('dens'+str(n),out,st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]);op=sys.argv[2]
    if op=='prep':prep(t);limits(t)
    elif op=='limits':limits(t)
    elif op=='pilot':
        for n,b in ((5,30),(6,28),(7,22)):
            rows=(t/f'w{n}-{b}').read_bytes().splitlines(True)[:4000];s=g.cpu()
            r=v.roll.body(t/'density',rows,0)
            print(n,b,len(rows),len(r[-1]),g.cpu()-s,flush=True)
    elif op in ('geom','density'):
        globals()[op](t,int(sys.argv[3]))
    else:raise ValueError(op)

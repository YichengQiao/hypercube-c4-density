from finish import *
import tempfile
def digest(x):return hashlib.sha256(x).hexdigest()
def process(t,b):
    rows=b.splitlines();o=solve(t,b)
    tail=o['checked'][3];result=[]
    if tail:
        data=''.join(f'{i} {len(ms)} '+rows[i].decode()+' '+' '.join(map(str,ms))+'\n'for i,ms in tail).encode()
        q=sp.check_output([t/'field','1','48'],input=data)
        for (i,ms),line in zip(tail,q.splitlines(),strict=True):
            j,n,node,*left=map(int,line.split())
            assert j==i and n==len(ms) and not left,(i,ms,node,left)
            result.append([i,ms,list(map(int,rows[i].split())),node])
    return o['checked'],result,o['cpu']
def small(t):
    st=geo.cpu();build(t);mk(t);fieldmake(t)
    out={};costs={}
    for a in (30,28,26,24):
        src=sp.check_output([t/'u','10',str(30-(52-a)//2)],stderr=sp.DEVNULL)
        p=sp.run([t/'g','5',str(a),'0'],input=src,capture_output=True,check=True)
        trace=list(map(int,p.stderr.split()));assert len(p.stdout.splitlines())==trace[-1]
        q,z,c=process(t,p.stdout)
        out[str(a)]=[len(src.splitlines()),digest(src),trace,digest(p.stdout),q,z];costs[str(a)]=c
        print(a,trace,q[:3],len(z),geo.cpu()-st,flush=True)
    f=P/'small.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=out,costs=costs,cpu=geo.cpu()-st),indent=1))
    else:assert out==json.loads(f.read_text())['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as tmp:small(Path(tmp))

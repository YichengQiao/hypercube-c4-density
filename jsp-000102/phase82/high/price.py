"""Role and degree pricing on fixed 17-edge physical words."""
from geometry import *
sys.path.insert(0,str(J/'phase80/connected'))
import field
def build(t):
    # Remove the two-private and target-star exchange tests that are
    # specific to distance 15. Use the original signed source field.
    s=field.src
    b=s.index('// Change the entire target star')
    end=s.index('for(int x=0;x<256;x++)if(plus[x]+minus[x]){',b)
    s=s[:b]+s[end:]
    assert 'pc(danger)' not in s
    for a,b in [('int,15>','int,17>'),('<15;','<17;'),('block+15','block+17'),('block[15]','block[17]'),('mask!=twice','mask!=seen'),('22-3*r','25-3*r'),('defects==53','defects==55'),('room<=10','room<=32')]:
        assert a in s;s=s.replace(a,b)
    (t/'field.cpp').write_text(s)
    cc(t/'field.cpp',t/'field')
    src=(J/'phase80/connected/mark.cpp').read_text()
    for a,b in [('15','17'),('32768','131072'),('n>=2','n>=1'),('r>7','r>8'),('sing[m])<2','sing[m])<1'),('size()<=26','size()<=32')]:
        assert a in src;src=src.replace(a,b)
    (t/'mark.cpp').write_text(src)
    cc(t/'mark.cpp',t/'mark')
def step(t,k,inp):
    res=run([t/'field',1,k],inp).stdout
    count=nodes=0
    b=[]
    for a,r in zip(inp.splitlines(),res.splitlines(),strict=True):
        w=a.split();v=r.split()
        assert w[:2]==v[:2] and len(w)==19+int(w[1])
        assert set(v[3:])<=set(w[19:])
        count+=len(v)-3;nodes+=int(v[2])
        if len(v)>3:b.append(b' '.join([w[0],str(len(v)-3).encode(),*w[2:19],*v[3:]])+b'\n')
    return [k,sha(res),count,nodes],b''.join(b)
def evaluate(t,g,start,n):
    W=json.loads(gzip.decompress((P/'words.gz').read_bytes()))['checked']['words'][str(g)]
    ws=W[start:start+n]
    assert ws
    t0=cpu();r=run([t/'mark'],''.join(' '.join(map(str,row))+'\n' for row in ws).encode())
    nb,labels=map(int,r.stderr.split());assert nb==len(ws)
    data=r.stdout
    out=dict(group=g,start=start,words=nb,labels=labels,digest=sha(data),stages=[])
    for k in (0,12,24):
        a,data=step(t,k,data)
        out['stages'].append(a)
        print(g,start,nb,labels,k,a[-2:],cpu()-t0,flush=True)
    out['tail']=[[start+int(row.split()[0]),*map(int,row.split()[19:])]for row in data.splitlines()]
    return out
if __name__=='__main__':
    if not __debug__:raise ValueError('no -O')
    g,start,n=map(int,sys.argv[1:4])
    with tempfile.TemporaryDirectory()as d:
        t=Path(d);s=cpu();build(t)
        record(P/f'd-{g}-{start}-{n}.gz',dict(checked=evaluate(t,g,start,n),cpu=cpu()-s))


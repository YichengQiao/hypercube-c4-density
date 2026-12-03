"""Necessary field constraints for one unspecified isolated addition."""
from price import *
from reduce import dup
def make(t):
    s=(t/'field.cpp').read_text()
    for a,b in [('int,17>','int,16>'),('<17;','<16;'),('defects==55','defects==48'),('size()-1-3*r','size()-2-3*r'),
        ('zmo<1','zmo<2'),('qG>=zmo','qG+1>=zmo'),('u=lowq(lo+a,hi+a),g=lowq(lo+a-b,hi+a-b)','u=(a+b?lowq(lo+a,hi+a):0),g=(a+b?lowq(lo+a-b,hi+a-b):0)'),
        ('qU+opp-u+lowq(d+a,d+a)>left','(a+b&&qU+opp-u+lowq(d+a,d+a)>left)'),
        ('qG-g+lowq(d+a-b,d+a-b)>=zmo','(a+b&&qG+1-g+lowq(d+a-b,d+a-b)>=zmo)')]:
        assert a in s;s=s.replace(a,b)
    (t/'distance.cpp').write_text(s)
    cc(t/'distance.cpp',t/'df')
    s=(t/'mark.cpp').read_text()
    (t/'m16.cpp').write_text(s.replace('17','16').replace('1+3*r','2+3*r').replace('r>8','r>7'))
    cc(t/'m16.cpp',t/'dm')
def go(t):
    st=cpu();W=dup(t)
    b=run([t/'dm'],''.join(' '.join(map(str,w))+'\n' for w in W).encode()).stdout
    print([(r.split()[0],r.split()[1])for r in b.splitlines()],flush=True)
    res=[]
    for k in [0,8,18]:
        o=run([t/'df',1,k],b).stdout
        bs=[]
        for r,f in zip(b.splitlines(),o.splitlines(),strict=True):
            w=r.split();a=f.split()
            assert w[:2]==a[:2] and set(a[3:])<=set(w[18:])
            if len(a)>3:bs.append(b' '.join([w[0],str(len(a)-3).encode(),*w[2:18],*a[3:]])+b'\n')
        res.append([k,sha(b),sha(o),sum(int(l.split()[1])for l in b.splitlines())])
        b=b''.join(bs); print(k,[(r.split()[0],r.split()[1])for r in b.splitlines()],cpu()-st,flush=True)
    tail=[list(map(int,e.split())) for e in b.splitlines()]
    return dict(checked=dict(words=W,stages=res,tail=tail),cpu=cpu()-st)
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);build(t);make(t)
        record(P/'dist.gz',go(t))


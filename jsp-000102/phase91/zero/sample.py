from setup import *
import itertools,gzip
def check(t,W,k):
    raw=b''.join(W);a=sp.check_output([t/('roles14'if k==14 else 'switch'),'roles'],input=raw)
    b=sp.check_output([t/f'm{k}'],input=raw)
    def masks(s):
        out={}
        for l in s.splitlines():
            i,n,*p=map(int,l.split())
            assert p[:k]==list(map(int,W[i].split())) and n==len(p)-k
            out[i]=set(p[k:])
        return out
    tight,full=map(masks,(a,b))
    assert all(s<=full[i]for i,s in tight.items())
    q=sp.check_output([t/('fld14'if k==14 else 'scalar'),'1','48'],input=b)
    nodes=0
    for (j,m),line in zip(full.items(),q.splitlines(),strict=True):
        i,n,v,*r=map(int,line.split());assert i==j and len(m)==n and not r
        nodes+=v
    return [len(W),sum(map(len,tight.values())),sum(map(len,full.values())),nodes,sha(raw),sha(b),sha(q)]
def run(t):
    st=cpu()
    cc(t,'m15',(D.parents[1]/'phase80/connected/mark.cpp').read_text())
    with(t/'w14').open('rb')as f:x=check(t,list(itertools.islice(f,137,None,811)),14)
    with(t/'grp.txt').open('rb')as f:v=b''.join(itertools.islice(f,193,None,3811))
    W=sp.check_output([t/'project'],input=v).splitlines(True)
    y=check(t,W,15)
    print(x[:4],y[:4])
    rep(D/'sample.json',dict(checked=[x,y],cpu=cpu()-st))
if __name__=='__main__':run(Path(sys.argv[1]))

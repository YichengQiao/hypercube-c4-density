from ledger import *
import field17
def run(t):
    st=geo.cpu()
    js=read()[0];rows=load()
    w={i:rows[i][1]for i in js}
    assert js
    io=field17.roles
    io.make(t)
    raw=''.join(' '.join(map(str,w[i]))+'\n'for i in js).encode()
    p=io.run([t/'mark'],raw)
    nb,labels=map(int,p.stderr.split());assert nb==len(js)
    x,data=io.step(t,24,p.stdout)
    out=[]
    for y in data.splitlines():
        j,n,*v=map(int,y.split());assert v[:17]==w[js[j]] and n==len(v)-17
        out.append([js[j],v[:17],v[17:]])
    print('labels',labels,'open',sum(len(r[2])for r in out))
    save('marks',dict(checked=[js,labels,geo.sha(p.stdout),x,out],cpu=geo.cpu()-st))
if __name__=='__main__':run(Path(sys.argv[1]).resolve())

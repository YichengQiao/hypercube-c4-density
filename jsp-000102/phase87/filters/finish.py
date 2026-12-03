from switch import *
sys.path.insert(0,str(J/'phase80/connected'))
import field
def fieldmake(t):
    h=J/'phase84/nine'
    (t/'field.cpp').write_text(field.src.replace("defects==53","defects==57"))
    a=(h/'quickfield.py').read_text().split("if __name__")[0].split("def quick(t):")[1]
    env=dict(HERE=h,sp=sp,t=t);exec("if True:\n"+a.split("    sp.run")[0],env)
    b=(h/'speed.py').read_text();exec(b[b.index('def speed'):b.index('if __name__')],env)
    env['speed'](t)
def solve(t,b):
    st=geo.cpu()
    p=sp.check_output([t/'switch','roles'],input=b)
    t1=geo.cpu()-st
    rows=[];words=b.splitlines()
    for l in p.splitlines():
        i,n,*z=map(int,l.split())
        assert n==len(z)-15 and 0<=i<len(words)
        assert z[:15]==list(map(int,words[i].split()))
        rows.append([i,n])
    q=sp.check_output([t/'field','1','24'],input=p)
    t2=geo.cpu()-st-t1
    tail=[];nodes=0
    for (i,n),l in zip(rows,q.splitlines(),strict=True):
        j,m,d,*a=map(int,l.split());assert (i,n)==(j,m)
        nodes+=d
        if a:tail.append([i,a])
    sha=lambda b:hashlib.sha256(b).hexdigest()
    return dict(checked=[len(rows),sum(n for i,n in rows),nodes,tail,sha(p),sha(q)],cpu=[t1,t2])
def full(t):
    st=geo.cpu();mk(t);fieldmake(t)
    xs=json.load(gzip.open(P/'sample.gz'));out={}
    for a,(_,_,trace,b)in xs.items():
        out[a]=solve(t,b.encode())
        print(a,out[a]['checked'][:3],len(out[a]['checked'][3]),out[a]['cpu'],flush=True)
    f=P/'finish.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(data=out,cpu=geo.cpu()-st),indent=1))
    elif '--trial' not in sys.argv:
        y=json.loads(f.read_text())['data'];assert set(y)==set(out)
        assert all(y[a]['checked']==v['checked']for a,v in out.items())
if __name__=='__main__':full(Path(sys.argv[1]).resolve())

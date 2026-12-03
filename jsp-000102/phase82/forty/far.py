"""Eliminate an ordered chamber pattern against the opposite 132-edge sheets."""
from replay import *
import resource,time
def cost():
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+c.ru_utime+c.ru_stime,c.ru_maxrss
def prep_phys(d):
    s=(D/'physical.cpp').read_text().replace('k<=4','k<=6')
    s=s.replace('36+2*k-m','(k<=4?36+2*k:k==5?44:46)-m')
    s=s.replace('gap==goal[5]-38','gap==0')
    sp.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',d/'phys2'],input=s.encode(),check=True)
def run(d,s,k,gpu=None):
    label=classify()['spectra']
    near=(d/('r'+k)).read_text().splitlines();out=[]
    for i,line in enumerate(near[1:]):
        j,num,live,n=map(int,line.split());assert i==j and live<=min(num,n)
        f=d/('p'+k+str(i)); assert f.stat().st_size==56*n
        if not n:out.append(None);continue
        v=label[i];q=v['q'][2:]+v['q'][:2]
        phys=list(map(int,sp.check_output([d/'phys2',f,*map(str,q)]).split()))
        assert phys[0]==n
        args=[s/'simd',s/'bank','512','unused']if not gpu else[gpu[0],s/'bank','512' if i not in (0,2,7) else '128',gpu[1]]
        res=sp.run(args,input=(' '.join(str(85-x)for x in q)+'\n').encode()+f.read_bytes(),capture_output=True,check=True)
        totals=[0]*8;h=hashlib.sha256()
        for y,r in enumerate(res.stdout.splitlines()):
            j,*row=map(int,r.split());assert y==j
            z=row[:1]+row[2:4]+row[5:]
            assert len(z)==8;h.update(str(z).encode())
            for p,u in enumerate(z):totals[p]+=u
        assert y+1==n
        log=res.stderr.decode().splitlines()
        assert int(log[-1].split()[0])==n
        nfar=sum(x+y for _,_,x,y in v['far'])
        assert log[0]==f"bank {2*len(v['far'])} {nfar}" and totals[0]==2*n*nfar
        logs=sorted([a,b]for a,b in zip(log[1:-1:2],log[2:-1:2],strict=True))
        assert len(logs)==totals[-1]
        out.append(dict(sha=sha(f),physical=phys,sem_sha=h.hexdigest(),totals=totals,log=logs))
        print(i,n,totals[-3:],flush=True)
    return dict(near=near,far=out)
if __name__=='__main__':
    d,s=map(Path,sys.argv[1:3]);k=sys.argv[3]
    if k=='prepare':prep_phys(d)
    else:
        t=time.monotonic();c=cost()[0]
        r=run(d,s,k,sys.argv[4:] or None)
        report=dict(checked=r,cpu_s=cost()[0]-c,wall_s=time.monotonic()-t,peak_kib=cost()[1])
        (d/('far'+k+'.json')).write_text(json.dumps(report,indent=1)+'\n')

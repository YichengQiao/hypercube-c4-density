from mass import *
import subprocess,hashlib,resource,time,re,argparse
sys.path.insert(0,str(J/'phase73/opposite'))
from prepare import order
def sha(f):
    with f.open('rb')as s:return hashlib.file_digest(s,'sha256').hexdigest()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def inspect(w,stem):
    src=w/(stem+'.in');out=w/(stem+'.out');err=w/(stem+'.txt')
    lines=err.read_text().splitlines()
    a,b,c=lines[0].split()
    assert a=='bank'
    q=tuple(85-int(u) for u in src.open().readline().split())
    mass=collect()[q];nums=sum(v+w for _,_,v,w in mass)
    assert int(b)==2*len(mass)and int(c)==nums
    n=sum(1 for _ in src.open())-1
    totals=[0]*10;left=[]
    for i,s in enumerate(out.open()):
        j,*l=map(int,s.split())
        assert i==j and len(l)==10 and l[0]==2*nums and l[6]>=l[7]>=l[8]>=l[9]
        totals=[a+b for a,b in zip(totals,l)]
        if l[-1]:left.append([j,l[-1]])
    assert n==i+1==int(lines[-1].split()[0])
    assert sum(s.startswith('OPEN ')for s in lines)==totals[-1]
    return dict(input=sha(src),sha=sha(out),n=n,q=list(q),totals=totals,left=left)
def run(o):
    t=cpu();w=o.work.resolve();d=collect()
    by=collections.defaultdict(list)
    for line in o.source.open():
        v=order(line);q=tuple(v[-6:]);assert q in d
        by[q].append(v)
    results={};timing={}
    for i,q in enumerate(d):
        if q not in by:continue
        stem=o.label+'-'+str(i)
        with (w/(stem+'.in')).open('w') as f:
            print(*(85-z for z in q),file=f)
            for row in by[q]:print(*row,file=f)
        b=cpu()
        with (w/(stem+'.in')).open()as f,(w/(stem+'.out')).open('w')as g,(w/(stem+'.txt')).open('w')as r:
            subprocess.run([w/'scan',w/'bank',str(o.batch),w/'f.ptx'],stdin=f,stdout=g,stderr=r,timeout=o.time,check=True)
        x=inspect(w,stem);timing[stem]=round(cpu()-b,3);results[stem]=x
        print(stem,len(by[q]),x['totals'][-3:],timing[stem],flush=True)
    info=dict(source=sha(o.source),bank=sha(w/'bank'),rows=results)
    r=dict(checked=info,times=timing,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=D/(o.label+'.json')
    if o.record:dest.write_text(json.dumps(r,indent=1)+'\n')
    assert json.loads(dest.read_bytes())['checked']==info
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('source',type=Path);p.add_argument('label')
    p.add_argument('--batch',type=int,default=192);p.add_argument('--time',type=int,default=300)
    p.add_argument('--record',action='store_true')
    run(p.parse_args())

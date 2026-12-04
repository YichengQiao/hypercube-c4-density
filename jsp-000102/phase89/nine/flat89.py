"""Full three-anchor flat coverage. All skips are necessary for minimal (m,a)."""
import flats,run
from three import *
def geo(d,m,a):
 u,v=flats.getbanks(d,m,a);n=m
 if len(v)<len(u):u,v,n=v,u,15-m
 seeds=[n,u.count(b'\n'),sha(u),v.count(b'\n'),sha(v)]
 path=d/f'bank{m}_{a}';path.write_bytes(u)
 f=d/f'flat{m}_{a}'
 with f.open('wb')as h:
    q=sp.run([d/'flat',str(m),str(a),str(n),path],input=v,stdout=h,stderr=sp.PIPE,check=True)
 trace=list(map(int,q.stderr.split()))
 with f.open('rb') as h:phys=list(map(int,sp.check_output([d/'physical',str(m),str(a)],stdin=h).split()))
 assert phys[0]==phys[1]==trace[-1]
 return f,[seeds,trace,phys,sha(f.read_bytes())]
def work(d,m,a,o):
 s=cpu();name=f'm{m}a{a}'
 fn=P/(name+'.gz');wr=d/'worker'
 wr.mkdir(exist_ok=True)
 for src,dst in [('fast','switch'),('field','field')]:
    if not(wr/dst).exists():(wr/dst).symlink_to(d/src)
 if o.record and fn.is_file():return True
 f,table=geo(d,m,a)
 count=table[1][-1]
 print(name,table[1],cpu()-s,flush=True)
 data=[];tail=[];before=cpu()
 ck=d/(name+'.partial')
 spent=0
 if o.record and ck.is_file():
    v=json.loads(ck.read_text())
    assert v['checked'][0]==table
    _,data,tail=v['checked']
    spent=v['decisions']
 def entry():
    return dict(checked=[table,data,tail],geometry=before-s,decisions=cpu()-before+spent,peak=resource.getrusage(-1).ru_maxrss)
 with f.open('rb')as h:
    for k in range(0,count,roll.B):
       xs=list(itertools.islice(h,roll.B))
       assert len(xs)==min(roll.B,count-k)
       if k<roll.B*len(data):continue
       z=roll.body(wr,xs,k);data.append(z)
       tail.extend(t for t in z[-1]if t[-1])
       if o.cpu and cpu()>o.cpu:ck.write_text(json.dumps(entry()));return False
    assert not h.read()
 out=entry()
 if o.record:fn.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
 else:assert out['checked']==json.load(gzip.open(fn))['checked']
 print(name,'open',len(tail),'total CPU',cpu(),flush=True)
 return True
def targets(m):
 return range(16,min(6*m,32)+1,2)
def main(o,d):
 if not o.reuse:
    run.build(d)
    flats.build(d,True)
 for m in o.m:
    for a in targets(m):
       if o.a and a not in o.a:continue
       if (o.cpu and cpu()>o.cpu)or not work(d,m,a,o):return
if __name__=='__main__':
 if not __debug__:raise ValueError()
 p=argparse.ArgumentParser()
 p.add_argument('m',type=int,nargs='+',choices=[4,5,6,7])
 p.add_argument('--a',type=int,nargs='+')
 p.add_argument('--dir',type=Path)
 p.add_argument('--record',action='store_true')
 p.add_argument('--reuse',action='store_true')
 p.add_argument('--cpu',type=int)
 o=p.parse_args()
 with tempfile.TemporaryDirectory()as temp:main(o,(o.dir or Path(temp)).resolve())

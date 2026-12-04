"""Reproduce the exact geometry streams and block decisions."""
from three import *
def build(d):
 d.mkdir(exist_ok=True)
 roll.prepare(d)
 import fast
 fast.build(d)
 compilegeo(d)
def streams(d,a,period=1):
 t=cpu();s=d/f's{a}';f=d/f'w{a}_{period}'
 prog=d/'u'
 if a==12:
    import peel
    peel.build_peel(d)
    prog=d/'peel'
 with s.open('wb')as h:sp.run([prog,'12',str(12+a//2)],stdout=h,check=True)
 with s.open('rb')as h:b=b''.join(itertools.islice(h,0,None,period))
 with f.open('wb')as h:
    r=sp.run([d/'three',str(a)],input=b,stdout=h,stderr=sp.PIPE,check=True)
 print('geometry',r.stderr.decode().strip(),cpu()-t,flush=True)
 return s,f,list(map(int,r.stderr.split()))
def report(d,a,period,reuse,record,n):
 t=cpu()
 if reuse:
    assert period==1
    s,f=(d/'p12'if a==12 else d/f's{a}'),d/f'w{a}'
    row=list(map(int,(d/f'seen{a}').read_text().splitlines()[0].split()))
 else:s,f,row=streams(d,a,period)
 assert row[0]==(s.read_bytes().count(b'\n')+period-1)//period
 assert row[-1]==f.read_bytes().count(b'\n')
 with f.open('rb')as h:phys=list(map(int,sp.check_output([d/'physical','3',str(a)],stdin=h).split()))
 assert phys[0]==phys[1]==row[-1]
 base=[row,phys,sha(s.read_bytes()),sha(f.read_bytes())]
 w=d/'worker'
 w.mkdir(exist_ok=True)
 for dst,src in [('switch','fast'),('field','field')]:
    if not (w/dst).exists():(w/dst).symlink_to(d/src)
 blocks=[];tail=[];start=cpu()
 print('base',base,'cpu',start-t,flush=True)
 with f.open('rb')as h:
    for k in range(0,row[-1],roll.B):
       if n and k>=n:break
       lines=list(itertools.islice(h,roll.B));assert len(lines)==min(roll.B,row[-1]-k)
       b=roll.body(w,lines,k)
       blocks.append(b);tail.extend(u for u in b[-1]if u[-1])
       if k%(roll.B*8)==0:print(k,cpu()-start,len(tail),flush=True)
 out=dict(checked=[base,blocks,tail],cpu=cpu()-t,decisions=cpu()-start,peak=resource.getrusage(-1).ru_maxrss)
 p=P/f'a{a}p{period}n{n}.json.gz'
 if record:p.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
 else:assert out['checked']==json.load(gzip.open(p))['checked']
 print('end',a,len(tail),out['cpu'],flush=True)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 x=argparse.ArgumentParser()
 x.add_argument('--dir',type=Path)
 x.add_argument('--reuse',action='store_true')
 x.add_argument('--existing',action='store_true')
 x.add_argument('--record',action='store_true')
 x.add_argument('--period',type=int,default=1)
 x.add_argument('--n',type=int,default=0)
 x.add_argument('a',type=int,nargs='+')
 o=x.parse_args()
 with tempfile.TemporaryDirectory()as tmp:
    d=(o.dir or Path(tmp)).resolve()
    if not o.reuse:build(d)
    for a in o.a:report(d,a,o.period,o.existing,o.record,o.n)

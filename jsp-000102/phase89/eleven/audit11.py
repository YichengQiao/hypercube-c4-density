"""Read contiguous blocks. By default rebuild small samples and every retry."""
from eleven import *
init()
def summary(sizes=range(2,8)):
 rows=[];retries=[]
 for m in sizes:
    result=[0]*8;cc=0.
    for a in targets(m):
       name=f'm{m}a{a}.gz'
       b=json.load(gzip.open(T/name));(base,parts,tail)=b['checked']
       _,trace,phys,_=base
       assert trace[-1]==phys[0]==phys[1]>=phys[2] and not tail
       cc+=b.get('geometry',0.)+b['decisions']
       k=0;v=[phys[0],0,0,0,0,0,phys[2],0]
       for x,n,q,last in parts:
           assert x==k and n==min(roll.B,phys[0]-k)>0
           assert 0<=q[0]<=min(n,q[1])
           assert q[3]==[[i-k,ms]for i,w,ms,nodes,open_ in last]
           for i,w,ms,nodes,open_ in last:
              assert x<=i<x+n and len(set(w))==len(w)==15 and nodes>0
              assert len(set(ms))==len(ms)>0 and not open_
              retries.append([m,a,i,w,ms,nodes])
              v[5]+=len(ms)
           v[4]+=len(last);v[7]+=1;k+=n
           for j,t in enumerate(q[:3]):v[j+1]+=t
       assert k==phys[0]
       for j,t in enumerate(v):result[j]+=t
       print(m,a,*v,flush=True)
    rows.append(dict(m=m,charts=result[0],rows=result[1],roles=result[2],steps=result[3],retry_rows=result[4],retry_roles=result[5],degree_four=result[6],blocks=result[7]))
    print(rows[-1], 'CPU',cc,flush=True)
 return rows,retries
def rerun(d,retries):
 run.build(d);compile89(d)
 sample=[]
 t=argparse.Namespace(record=False,cpu=0)
 for m,a in [(3,18),(4,20),(5,24),(6,24),(7,26)]:
    work(d,m,a,t)
    xs=(d/f'flat{m}_{a}').read_bytes().splitlines(True)
    sample+=xs[::max(1,len(xs)//257)]
 assert sample
 def compare(raw):
    y=[sp.check_output([d/k,'roles'],input=raw)for k in ('reference','switch','fast')]
    assert y[0]==y[1]==y[2]
    return y[0]
 raw=b''.join(sample);ref=compare(raw)
 out=dict(controls=len(sample),input=sha(raw),roles=sha(ref))
 raw=''.join(' '.join(map(str,w))+'\n'for m,a,i,w,ms,n in retries).encode()
 r=compare(raw);rows=[]
 for j,(line,(m,a,i,w,ms,steps))in enumerate(zip(r.splitlines(),retries,strict=True)):
    k,n,*xs=map(int,line.split())
    assert k==j and len(xs)==15+n and xs[:15]==w and set(ms)<=set(xs[15:])
    rows.append(' '.join(map(str,[j,len(ms),*w,*ms]))+'\n')
 data=''.join(rows).encode()
 y=sp.check_output([d/'field','1','48'],input=data)
 for j,(line,(m,a,i,w,ms,n))in enumerate(zip(y.splitlines(),retries,strict=True)):
    assert list(map(int,line.split()))==[j,len(ms),n]
 out.update(retry_rows=len(retries),retry_roles=sha(r),retry_input=sha(data),retry_output=sha(y))
 return out
if __name__=='__main__':
 if not __debug__:raise ValueError()
 st=cpu()
 if '--three'in sys.argv:summary([3]);sys.exit()
 f=T/'audit.json'
 rows,retries=summary()
 if '--summary'in sys.argv:
    assert rows==json.loads(f.read_text())['checked']['rows']
 else:
    with tempfile.TemporaryDirectory()as tmp:ctl=rerun(Path(tmp),retries)
    result=dict(checked=dict(rows=rows,controls=ctl),cpu=cpu()-st)
    if '--record'in sys.argv:f.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result['checked']==json.loads(f.read_text())['checked']
 print('CPU',cpu()-st,flush=True)

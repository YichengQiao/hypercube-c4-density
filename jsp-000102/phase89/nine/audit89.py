"""Read contiguous blocks. By default rebuild small samples and every retry."""
from flat89 import *
def summary(sizes=range(3,8)):
 rows=[];retries=[]
 for m in sizes:
    result=[0]*8;cc=0.
    for a in ([12,14,16,18]if m==3 else targets(m)):
       name=f'a{a}p1n0.json.gz'if m==3 else f'm{m}a{a}.gz'
       b=json.load(gzip.open(P/name));(base,parts,tail)=b['checked']
       if m==3:trace,phys,_,_=base
       else:_,trace,phys,_=base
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
    print(rows[-1], 'CPU (m=3 decisions alone)',cc,flush=True)
 return rows,retries
def rerun(d,retries):
 run.build(d);flats.build(d,True)
 run.report(d,18,1,False,False,0)
 sample=(d/'w18_1').read_bytes().splitlines(True)[::13]
 t=argparse.Namespace(record=False,cpu=0)
 for m,a in [(4,24),(5,26),(6,26),(7,28)]:
    work(d,m,a,t)
    sample+=(d/f'flat{m}_{a}').read_bytes().splitlines(True)[:500]
 for m,a in [(4,18),(5,20),(6,20),(7,26)]:
    u,v=flats.getbanks(d,m,a);n=m
    if len(v)<len(u):u,v,n=v,u,15-m
    lines=v.splitlines(True)
    sub=b''.join(lines[(2*i+1)*len(lines)//26]for i in range(13))
    b=d/'idx';b.write_bytes(u)
    xs=sp.check_output([d/'flat',str(m),str(a),str(n),b],input=sub,stderr=sp.DEVNULL).splitlines(True)
    assert xs
    sample+=xs[::max(1,len(xs)//257)]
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
 f=P/'audit.json'
 rows,retries=summary()
 if '--summary'in sys.argv:
    assert rows==json.loads(f.read_text())['checked']['rows']
 else:
    with tempfile.TemporaryDirectory()as tmp:ctl=rerun(Path(tmp),retries)
    result=dict(checked=dict(rows=rows,controls=ctl),cpu=cpu()-st)
    if '--record'in sys.argv:f.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result['checked']==json.loads(f.read_text())['checked']
 print('CPU',cpu()-st,flush=True)

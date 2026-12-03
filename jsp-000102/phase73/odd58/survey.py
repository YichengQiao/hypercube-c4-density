"""Bounded runs of the primary matching screen, saving one independently replayable block at a time."""
from run import *
import itertools,struct
def mark(v):
 a=v.split()
 return bool(int(a[6])+int(a[12]))
def digest(x):return hashlib.sha256(x).hexdigest()
def run(o):
    t=cpu();clock=time.monotonic();p=o.work;kernel=o.kernel or 'cpu'
    stem=o.stem
    with (p/o.input).open('rb')as f:
        cases=((i,row)for i,row in enumerate(f)if o.use=='all' or mark(row)==(o.use=='tight'))
        num=0
        while batch:=list(itertools.islice(cases,o.chunk)):
            num+=1
            if num<o.start:continue
            if num>o.end:break
            a=cpu();wall=time.monotonic()
            timeout=o.cap-(wall-clock)
            if timeout<1:raise TimeoutError('incomplete survey')
            doc=b''.join(r for _,r in batch)
            result=subprocess.check_output([p/o.exe,p/'bank',str(o.batch),kernel],input=doc,timeout=timeout)
            rows=result.splitlines();assert len(rows)==len(batch)
            sha=hashlib.sha256();miss=[];sums=[0,0,0]
            for j,v in enumerate(rows):
               x=v.split();assert int(x[0])==j
               k=list(map(int,x[-3:]))
               for b,u in enumerate(k):sums[b]+=u
               sha.update(struct.pack('<QQQ',batch[j][0],*k[:2]))
               if k[-1]:miss.append((batch[j][0],k[-1]))
            ck=json.loads(json.dumps(dict(rows=len(rows),first=batch[0][0],last=batch[-1][0],input=digest(doc),comparison=sha.hexdigest(),sums=sums,miss=miss)))
            obj=dict(checked=ck,cpu_s=cpu()-a,wall=time.monotonic()-wall,ptx=digest(o.kernel.read_bytes())if o.kernel else None)
            dst=D/f'{stem}{num:02d}.json'
            if o.record:dst.write_text(json.dumps(obj,indent=2)+'\n')
            else:assert json.loads(dst.read_text())['checked']==ck
            print(num,sums,len(miss),'cost',round(cpu()-t,1),round(time.monotonic()-clock,1),flush=True)
        if o.end==999 and o.start==1 and not o.record:
            assert num==len(list(D.glob(stem+'[0-9][0-9].json')))
if __name__=='__main__':
    x=argparse.ArgumentParser()
    x.add_argument('work',type=Path);x.add_argument('--kernel',type=Path);x.add_argument('--record',action='store_true')
    x.add_argument('--chunk',type=int,default=160000);x.add_argument('--batch',type=int,default=175)
    x.add_argument('--start',type=int,default=1);x.add_argument('--end',type=int,default=999)
    x.add_argument('--exe',default='judge');x.add_argument('--stem',default='tight')
    x.add_argument('--input',default='all');x.add_argument('--use',choices=['tight','loose','all'],default='tight')
    x.add_argument('--cap',type=int,default=1200)
    run(x.parse_args())

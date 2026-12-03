"""Balanced far batches for p=246. Only selected shapes contribute to a receipt."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'far'))
from run import cpu,sha,argparse,collect,subprocess,collections,gzip,json,resource

def run(o):
    t=cpu();index={q:i for i,q in enumerate(collect(132))}
    w=o.work.resolve();keys=collections.defaultdict(list);files={}
    for q,k in index.items():
        f=files[k]=(w/(o.name+'-'+str(k)+'.in')).open('w')
        print(*(85-x for x in q),file=f)
    for i,s in enumerate(o.source.open()):
        if i%o.step:continue
        row=list(map(int,s.split()));k=index[tuple(row[13:])]
        drop=246-sum(t.bit_count() for t in row[1:13])
        if not o.min<=drop<=o.max or k not in o.k:continue
        files[k].write(s);keys[k].append(i)
    for f in files.values():f.close()
    result={};times={}
    for q,k in index.items():
        if not keys[k]:continue
        stem=o.name+'-'+str(k)
        dst=w/(stem+'.out');diag=w/(stem+'.txt');ts=cpu()
        with (w/(stem+'.in')).open('rb')as f,dst.open('wb')as g,diag.open('wb')as z:
            subprocess.run([w/'scan',w/'bank',str(o.batch),w/'f.ptx'],stdin=f,stdout=g,stderr=z,timeout=o.time,check=True)
        base=collect(132)[q]
        total=sum(x[2]for x in base);ps=[0]*10;left=[]
        with diag.open()as f:
            assert f.readline().split()==['bank',str(len(base)),str(total)]
            count=0
            for s in f:count+=s.startswith('OPEN')
            assert int(s.split()[0])==len(keys[k])
        for i,s in enumerate(dst.open()):
            j,*row=map(int,s.split());assert j==i and row[0]==2*total and len(row)==10
            assert row[-4]>=row[-3]>=row[-2]>=row[-1]
            ps=[v+x for v,x in zip(ps,row)]
            if row[-1]:left.append([keys[k][i],i,row[-1]])
        assert i+1==len(keys[k])and count==ps[-1]
        result[str(k)]=dict(q=list(q),n=i+1,sha=sha(dst),stats=ps,left=left)
        times[k]=round(cpu()-ts,3)
        print(k,i+1,ps[-4:],len(left),times[k],flush=True)
    data=dict(source=sha(o.source),step=o.step,loss=[o.min,o.max],groups=list(o.k),rows=result)
    rec=dict(checked=data,timing=times,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    lock=D/(o.name+'.json.gz')
    if o.record:lock.write_bytes(gzip.compress(json.dumps(rec,separators=(',',':')).encode(),mtime=0))
    assert json.loads(gzip.decompress(lock.read_bytes()))['checked']==data
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('source',type=Path);p.add_argument('name')
    for k,n in [('batch',256),('step',1),('min',0),('max',250),('time',260)]:p.add_argument('--'+k,type=int,default=n)
    p.add_argument('--k',type=int,nargs='+',default=list(range(9)))
    p.add_argument('--record',action='store_true')
    run(p.parse_args())

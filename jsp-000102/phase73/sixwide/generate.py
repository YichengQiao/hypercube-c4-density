"""All 130-edge six-cubes with minimum direction of size 18, 19 or 20."""
import os,sys,argparse,hashlib,json,gzip,resource,subprocess,tempfile,time,struct,collections
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def run(o):
    t=cpu();m=o.m
    ref=J/'phase64/census'
    cat=json.loads((J/"phase63/nextfaces/high-five.json").read_bytes())
    data=''.join(f"{k} {w%2**64} {w>>64} {s}\n"for k,w,s in cat).encode()
    text=(ref/'six.cpp').read_text().replace('target==131||target==132','target==130')
    text=text.replace('join>target/6',f'join!={m}')
    if m<=19:text=text.replace('roots[54]=roots54(g);','')
    out=o.output
    counts=collections.Counter()
    cc=['g++','-std=c++20','-march=native','-O3']
    with tempfile.TemporaryDirectory()as tmp, tempfile.TemporaryFile()as raw, tempfile.TemporaryFile()as words:
        a=Path(tmp)/'enum';b=Path(tmp)/'canon'
        subprocess.run(cc+['-I'+str(ref),'-x','c++','-','-o',a],input=text.encode(),check=True,capture_output=True)
        r=subprocess.run([a,'130',str(o.stride),str(int(o.stride>1))],input=data,stdout=raw,stderr=subprocess.PIPE,check=True)
        logs=r.stderr.decode().splitlines();print(logs,round(cpu()-t,3),flush=True)
        if o.stride>1:return
        raw.seek(0)
        subprocess.run(cc+[ref/'canon.cpp','-o',b],check=True,capture_output=True)
        subprocess.run([b],stdin=raw,stdout=words,check=True)
        raw.seek(0);words.seek(0)
        hs=hashlib.sha256();sig=hashlib.sha256();anchors=n=mass=0
        with (out/f'w{m}.gz').open('xb')as f, gzip.GzipFile(fileobj=f,mode='wb',mtime=0,compresslevel=2)as g:
            while s:=raw.read(2**20):hs.update(s);g.write(s)
        with (out/f'u{m}.gz').open('xb')as f, gzip.GzipFile(fileobj=f,mode='wb',mtime=0,compresslevel=3)as g:
            for line in words:
                q=list(map(int,line.split()))
                v=tuple(sorted(x.bit_count()for x in q[:6]))
                assert v[0]==m and sum(v)==130 and q[-1]>0 and 46080%q[-2]==0
                val=struct.pack('<8I',*q);g.write(val);sig.update(val)
                counts['-'.join(map(str,v))]+=1
                mass+=q[-2];n+=1;anchors+=q[-1]
    assert anchors==sum(int(line.split()[6])for line in logs[1:])
    summary=dict(minimum=m,anchored=anchors,representatives=n,labelled=mass,
                 input_hash=hs.hexdigest(),output_hash=sig.hexdigest(),spectra=counts)
    result=dict(checked=summary,cpu_s=round(cpu()-t,3),log=logs,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dst=D/(str(m)+'.json')
    if o.record:dst.write_bytes((json.dumps(result,indent=1)+'\n').encode())
    assert summary==json.loads(dst.read_bytes())['checked']
    print(m,n,mass,len(counts),result['cpu_s'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('m',type=int,choices=[18,19,20])
    p.add_argument('--stride',type=int,default=1)
    p.add_argument('--record',action='store_true')
    p.add_argument('--output',type=Path,required=True)
    run(p.parse_args())

from pathlib import Path
import hashlib,json,struct,subprocess,tempfile,gzip,argparse,time,resource
D=Path(__file__).resolve().parent
J=D.parents[1]
def cpu():
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 return r.ru_utime+r.ru_stime+time.process_time()
def seeds():
 lo=[]
 for n in range(18,22):
    src=gzip.decompress((J/f'phase73/atlas/u{n}.gz').read_bytes())
    lo.extend(r[:7]for r in struct.iter_unpack('<8I',src)if 26 in [v.bit_count()for v in r[:6]])
 hi=[r[:7]for r in json.loads(gzip.decompress((J/'phase64/census/atlas131.json.gz').read_bytes()))['graphs']if 25 in [v.bit_count()for v in r[:6]]]
 assert(len(lo),len(hi))==(421,482)
 return ''.join(str(len(b))+'\n'+''.join(' '.join(map(str,v))+'\n'for v in b)for b in [lo,hi]).encode()
def seal(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def run(o):
 t=cpu();wall=time.monotonic()
 dat=seeds()
 with tempfile.TemporaryDirectory()as td:
    p=o.work or Path(td)
    if not (p/'all').exists():subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'all.cpp','-o',p/'all'],check=True)
    out=p/('out'+str(o.step))
    b=cpu()
    c=subprocess.check_output([p/'all',str(o.step),out],input=dat,timeout=o.timeout)
    counts,*rows=[list(map(int,s.split()))for s in c.splitlines()]
    assert out.stat().st_size==counts[3]*58+counts[2]*2+421*24
    obj=dict(checked=dict(counts=counts,rows=rows,input=hashlib.sha256(dat).hexdigest(),stream=seal(out)),cpu_s=cpu()-t,match_s=cpu()-b,elapsed=time.monotonic()-wall,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=D/f'out{o.step}.json'
    if o.record:dest.write_text(json.dumps(obj,indent=2)+'\n')
    else:assert json.loads(dest.read_text())['checked']==obj['checked']
    print(obj)
if __name__=='__main__':
 a=argparse.ArgumentParser()
 a.add_argument('--step',type=int,default=1);a.add_argument('--work',type=Path)
 a.add_argument('--record',action='store_true');a.add_argument('--timeout',type=int,default=190)
 run(a.parse_args())

"""Count ordinary-maximal allocations modulo exchanging the two layers."""
from pathlib import Path
import subprocess,gzip,struct,time,sys,argparse,tempfile,resource,json,hashlib
D=Path(__file__).resolve().parent;C=D.parent/'colors';sys.path.insert(0,str(C))
from count import entries
def load(f):return json.loads(gzip.decompress(f.read_bytes()))
def cpu():
    z=resource.getrusage(resource.RUSAGE_CHILDREN)
    return z.ru_utime+z.ru_stime+time.process_time()
def sha(a):return hashlib.sha256(a).hexdigest()
def inputs(k):
    if k=='small':return entries()
    return [(h,int(w,16))for h,*_,w in load(C/(k+'.json.gz'))]
def run(o):
    start=cpu();wall=time.monotonic();m={};tests={}
    with tempfile.TemporaryDirectory()as t:
        e=Path(t)/'run'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'check.cpp','-o',e],check=True)
        for k in ('small','exact','dom'):
            t=cpu();data=inputs(k)[::o.skip]
            inp=b''.join(h.to_bytes(8,'little')+v.to_bytes(48,'little')for h,v in data)
            output=subprocess.check_output([e],input=inp,timeout=o.limit)
            vals=[a for a, in struct.iter_unpack('<Q',output)]
            assert len(vals)==len(data)
            if k=='small':assert vals==[r[3]for r in load(C/'size.json.gz')[::o.skip]]
            m[k]=dict(inp_sha=sha(inp),out_sha=sha(output),total=sum(vals),positive=sum(v>0 for v in vals),
                       maximum=max(vals),len=len(vals),values=vals)
            tests[k]=round(cpu()-t,3)
            print(k,{x:y for x,y in m[k].items()if x!='values'},tests[k],flush=True)
    stats=dict(cpu_s=cpu()-start,wall_s=time.monotonic()-wall,times=tests,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(stats)
    if o.skip==1:
        dst=D/'check.json.gz';ck=dict(outputs=m,source={p.name:sha(p.read_bytes())for p in [D/'check.cpp',D/'check.py']})
        if o.record:dst.write_bytes(gzip.compress(json.dumps(dict(checked=ck,metrics=stats),separators=(',',':')).encode(),mtime=0))
        else:assert ck==load(dst)['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--skip',type=int,default=1);p.add_argument('--limit',type=int,default=125)
    p.add_argument('--record',action='store_true');run(p.parse_args())

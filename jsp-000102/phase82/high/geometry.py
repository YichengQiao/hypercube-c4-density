import gzip,json,hashlib,resource,subprocess as sp,sys,tempfile,time
from pathlib import Path
P=Path(__file__).resolve().parent
J=P.parents[1]
sys.path.insert(1,str(P.parent/'radius'))
import classes
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def cc(src,exe):sp.run(['g++','-std=c++20','-O3','-march=native','-I',P,src,'-o',exe],check=True)
def run(cmd,b=b''):return sp.run(list(map(str,cmd)),input=b,check=True,capture_output=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def main(t):
    start=cpu()
    cc(J/'phase81/axis/upper.cpp',t/'seed')
    cc(P/'one.cpp',t/'one')
    src=(P/'minimal.cpp').read_text().replace('assert(len>=17);','if(len<17)ok=false;').replace('int deg[256]','bool ok=true;int deg[256]').replace('cases++;','cases++;cout<<ok<<"\\n";')
    (t/'min.cpp').write_text(src)
    cc(t/'min.cpp',t/'min')
    W={};info=[];K=set()
    for a in [30,28,26,24]:
        n=8 if a<=26 else 9
        raw=run([t/'seed',n,3*n-(a if n==8 else 54-a)//2]).stdout
        ret=run([t/'one',a],raw)
        result=run([t/'min'],ret.stdout).stdout.splitlines()
        order=[]
        for ln,flag in zip(ret.stdout.splitlines(),result[:-1],strict=True):
            if flag==b'0':continue
            assert flag==b'1'
            w=list(map(int,ln.split()));k=classes.chart(w)
            if k in K:continue
            K.add(k);order.append(w)
        print(a,len(raw.splitlines()),ret.stderr,result[-1],len(order),cpu()-start,flush=True)
        W[str(a)]=order
        info.append([a,sha(raw),sha(ret.stdout),list(map(int,ret.stderr.split())),result.count(b'1'),list(map(int,result[-1].split())),len(order)])
    return dict(checked=dict(words=W,info=info),cpu=cpu()-start)
def record(file,obj):
    if '--record' in sys.argv:file.write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(file.read_bytes()))['checked']==obj['checked']
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    with tempfile.TemporaryDirectory()as d:record(P/'words.gz',main(Path(d)))

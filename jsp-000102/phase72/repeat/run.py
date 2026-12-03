from pathlib import Path
import sys,os,struct,gzip,json,time,tempfile,subprocess,resource,argparse,hashlib
D=Path(__file__).resolve().parent;P=D.parent
sys.path.insert(0,str(P/'mixed'));sys.path.insert(0,str(P/'extension'))
from run import cases,isolated
from roots import cpu,charts
def sha(b):return hashlib.sha256(b).hexdigest()
def call(o):
    clock=cpu();w=time.monotonic()
    mix=o.mode.isdigit()
    src=P/('mixed'if mix else 'extension')
    if mix:
        raw=gzip.decompress((o.data/('v'+o.mode+'.gz')).read_bytes());assert len(raw)%32==0
        r=json.loads((src/('gpu'+o.mode+'.json')).read_bytes())['checked'];assert r['atlas']==sha(raw)
        large=charts(132)
        total=len(raw)//32;small=(v[:6]for v in struct.iter_unpack('<8I',raw))
        jobs=[(h,p)for h,g in cases('same')for p in (g,g[::-1])]
    else:
        low=o.mode in ('one','two')
        if low:
            if o.mode=='one':jobs=[(h,g)for h,q,g in isolated()for _ in range(6)]
            else:jobs=[(h,g)for h,g in cases('same')for _ in range(21)]
            o.cpu=True
        else:jobs=cases(o.mode)
        large=charts(131 if o.mode=='same' else 132);small=charts(132 if low else 131);total=len(small)
        r=json.loads((src/(o.mode+'.json')).read_bytes())if (src/(o.mode+'.json')).exists()else {}
    ids=range(o.start,o.stop or len(jobs))
    with tempfile.TemporaryDirectory()as td, tempfile.TemporaryFile()as inputs:
        wd=Path(td);x=wd/'go'
        driver=(P/'mixed/driver.hpp').read_text().replace('43-it->','overall-it->')
        (wd/'launch.h').write_text(driver)
        opts=['-I'+str(wd),'-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
        s=D/'scan.cpp'
        if o.cpu:
            import cpu as engine
            src=engine.make(s.read_text());s=wd/'scan.cpp';s.write_text(src)
            opts=['-I'+str(D)]
        subprocess.run(['g++','-O3','-march=native','-std=c++20',s,*opts,'-o',x],check=True)
        def put(row):inputs.write((' '.join(map(str,row))+'\n').encode())
        for n,ls in [(len(large),large),(total,small)]:
            put([n])
            for a in ls:put(a)
        for i in ids:
            h,g=jobs[i];put([i,h,*g[0],*g[1]])
        inputs.seek(0)
        data=subprocess.run([x,o.mode],stdin=inputs,capture_output=True,check=True,env={**os.environ,'FILTER_PTX':str(o.ptx.resolve())},timeout=o.time)
    out=[]
    for i,line in zip(ids,data.stdout.splitlines(),strict=True):
        a=list(map(int,line.split()))
        if r:
            ref=r['rows'][i];cols='id spectra viable test132 test130 retest132 pairs fit85 fit36'.split()if mix else 'id spectra viable test0 test1 retest0 pairs fit_joins fit36'.split()
            assert a[:9]==[ref[k]for k in cols],(i,a,ref)
        out.append(a)
    rec=dict(mode=o.mode,start=o.start,stop=ids.stop,rows=out,ptx_sha=None if o.cpu else sha(o.ptx.read_bytes()),cpu_s=round(cpu()-clock,3),wall_s=round(time.monotonic()-w,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print({k:v for k,v in rec.items()if k!='rows'},'summary',[sum(v)for v in zip(*out)])
    path=D/f'{o.mode}-{o.start}-{ids.stop}.json.gz'
    if o.record:path.write_bytes(gzip.compress(json.dumps(rec).encode(),mtime=0))
    elif path.exists():assert json.loads(gzip.decompress(path.read_bytes()))['rows']==out
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['18','19','20','21','single','parent','same','one','two'])
    p.add_argument('--cpu',action='store_true')
    p.add_argument('--data',type=Path,default=D.parents[2]/'.publication-work')
    p.add_argument('--ptx',type=Path,default=D.parents[2]/'.publication-work/repeat72.ptx')
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int)
    p.add_argument('--time',type=int,default=280);p.add_argument('--record',action='store_true')
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    call(p.parse_args())



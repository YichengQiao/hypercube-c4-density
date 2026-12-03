"""Joint extension of profile-A shores, including one-edge deletions of maximal charts."""
from pathlib import Path
import sys,os
D=Path(__file__).resolve().parent
M=D.parent/'mixed'
sys.path.insert(0,str(M))
from roots import J,cpu,near,charts,hashlib,json,gzip,tempfile,subprocess,time,resource,argparse

def isolated():
    rows=json.loads(gzip.decompress((D.parent/'p247/atlas.json.gz').read_bytes()))['checked']
    for c in rows:
        for w,_,ds in c['reps']:
            v=int(w,16)
            if v.bit_count()!=247:continue
            assert ds==[[-1,1]]
            g=[[0]*6 for z in (0,1)]
            for x in range(64):
                for i in range(6):
                    if x>>i&1:continue
                    index=x%(1<<i)+((x>>(i+1))<<i)
                    for layer in g:
                        if v&1:layer[i]|=1<<index
                        v>>=1
            assert not v and [x.bit_count()+y.bit_count() for x,y in zip(*g)]==c['q']
            yield int(c['h'],16),c['q'],g

def cases(mode):
    if mode=='same':return [(h,s)for h,q,s in near()]
    if mode=='single':
        allcases=list(isolated())
        assert len(allcases)==345
    else:
        allcases=list(near())
        assert len(allcases)==74
    times=6 if mode=='parent' else 1
    return [(h,u)for h,q,s in allcases for u in [s,s[::-1]]for _ in range(times)]
def make(mode):
    text=(M/'screen.cpp').read_text()
    text=text.replace('readBank(130)','readBank(131)')
    if mode=='same':text=text.replace('readBank(132)','readBank(131)')
    if mode=='parent':
        forced=(D.parent/'highnew/forced.hpp').read_text()
        driver=(M/'driver.hpp').read_text()
        text=text.replace('#include "../highnew/forced.hpp"',forced)
        text=text.replace('#include "driver.hpp"',driver)
        text=text.replace('43-','44-').replace('n==85','n==84').replace('.n-85','.n-84').replace('.n<85','.n<84')
        text=text.replace('Map best[2];','req[id%6]++; Map best[2];')
        text=text.replace('if(k==1){','if(k==1 && false){')
    return text
def main(o):
    t=cpu();wall=time.monotonic()
    fields='id spectra viable test0 test1 retest0 pairs fit_joins fit36 nodes unknown'.split()
    jobs=cases(o.mode)
    ids=range(o.start,o.stop or len(jobs))
    assert ids and ids.stop<=len(jobs)
    with tempfile.TemporaryDirectory()as td,tempfile.TemporaryFile()as inp:
        def line(items):
            inp.write((' '.join(map(str,items))+'\n').encode())
        for n in ([131,131] if o.mode=='same' else [132,131]):
            G=charts(n);line([len(G)])
            for words in G:line(words)
        for i in ids:
            h,pair=jobs[i]
            line([i,h,*pair[0],*pair[1]])
        inp.seek(0)
        exe=Path(td)/'test'
        opts=[]
        if o.ptx:
            os.environ['FILTER_PTX']=str(o.ptx.resolve())
            opts=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
        text=make(o.mode)
        subprocess.run(['g++','-std=c++20','-march=native','-O3','-I'+str(M),'-x','c++','-',*opts,'-o',exe],input=text.encode(),check=True)
        r=subprocess.run([exe],stdin=inp,capture_output=True,timeout=o.time,text=True)
        if r.returncode:
            print(r.stderr[-1024:])
            raise RuntimeError('inspect last batch')
        rows=[dict(zip(fields,map(int,line.split()),strict=True)) for line in r.stdout.splitlines()]
        assert [x['id']for x in rows]==list(ids)
        rec=dict(mode=o.mode,rows=rows,cpu_s=round(cpu()-t,3),wall_s=round(time.monotonic()-wall,3),
                 peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,code_sha=hashlib.sha256(text.encode()).hexdigest())
        if o.ptx:rec['ptx_sha']=hashlib.sha256(o.ptx.read_bytes()).hexdigest()
        if o.output:
            if o.output.exists():assert rows==json.loads(o.output.read_bytes())['rows']
            else:o.output.write_bytes((json.dumps(rec,indent=1)+'\n').encode())
        print({k:sum(x[k] for x in rows)for k in fields[1:]},rec['cpu_s'],rec['wall_s'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['single','parent','same'])
    p.add_argument('--ptx',type=Path)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int)
    p.add_argument('--time',type=int)
    p.add_argument('--output',type=Path)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    main(p.parse_args())

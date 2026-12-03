"""Reconstruct both overlap routes, including the two upstream integer sieves."""
from make import data,D
from independent import independent,text
import argparse,hashlib,gzip,json,resource,subprocess,sys,tempfile,time
from collections import Counter
from pathlib import Path

J=D.parents[1]
def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+c.ru_utime+c.ru_stime
def quotas(full):
    path=J/'phase69/middle'
    if full:
        for name in ('scan','quota'):
            subprocess.run([sys.executable,'-B',name+'.py','39'],check=True,cwd=path)
    def read(name):return json.loads(gzip.decompress((path/(name+'-39.json.gz')).read_bytes()))['checked']
    indices=read('quota')['ids'];rows=read('rows')['rows']
    splits=[]
    for r in indices:
        _,w,*v=rows[r]
        if sorted(v)!=[39,40,41,42,42,43]:continue
        assert v[-1]==39
        H=int(w,16)
        assert H.bit_count()==12
        splits.append((H&0xffffffff).bit_count())
    assert Counter(splits)=={6:355}
    return len(splits)

def run(full):
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'overlap'
        subprocess.run(['g++','-std=c++17','-O3','-march=native',D/'extend.cpp','-o',exe],check=True)
        lines=subprocess.check_output([exe,'all'],input=data(),text=True).splitlines()
    tab,second=independent()
    raw=sorted([tuple(map(int,l.split()[1:])) for l in lines if l.startswith('rec ')])
    assert raw==tab and text(tab).encode()==(D/'patterns.txt').read_bytes()
    summary=[l for l in lines if not l.startswith(('rec ','remain '))]
    rest=Counter(l for l in lines if l.startswith('remain '))
    assert rest=={'remain  40 41 42 42 43':376}
    assert 'join 264 264 132 80 67 41 1 0' in lines
    assert sum(int(l.split()[-1]) for l in lines if l.startswith('join '))==376
    src=[D/n for n in ('make.py','extend.cpp','independent.py','Opposite70.lean','patterns.txt','replay.py')]
    src.extend(J/('phase69/three246/'+n+'.py')for n in ('scan','align','far'))
    src.extend(J/('phase64/census/atlas'+n+'.json.gz')for n in ('131','132'))
    src.extend(J/('phase69/middle/'+n+'-39.json.gz') for n in ('rows','quota'))
    return dict(summary=summary,rest=rest,second=second,quota_rows=quotas(full),
                sha256={f.relative_to(J).as_posix():hashlib.sha256(f.read_bytes()).hexdigest()for f in src})

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--full',action='store_true')
    ap.add_argument('--record',action='store_true')
    a=ap.parse_args();t=cpu();s=time.perf_counter()
    v=json.loads(json.dumps(run(a.full)))
    log=dict(checked=v,cpu_s=round(cpu()-t,3),wall_s=round(time.perf_counter()-s,3),
             child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,full=a.full)
    path=D/'receipt.json'
    if a.record:path.write_text(json.dumps(log,indent=2)+'\n')
    else:assert v==json.loads(path.read_bytes())['checked']
    print(log)
if __name__=='__main__':main()

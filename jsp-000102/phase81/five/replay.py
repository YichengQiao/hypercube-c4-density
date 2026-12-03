"""Regenerate minimum-five and additional minimum-seven physical charts."""
import argparse
import hashlib
import json
import resource
import shutil
import subprocess as sp
import sys
import tempfile
import time
from pathlib import Path
from params import rows

here=Path(__file__).resolve().parent
checks=here.parents[1]/'phase80/connected'
sys.path.insert(0,str(checks))
import field

def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(65536),b''): h.update(block)
    return h.hexdigest()

def make(t):
    for name in ['upper','small','shore','two','light','last','gauge','mark']:
        source={'upper':here.parent/'axis','mark':checks}.get(name,here)/(name+'.cpp')
        sp.run(['g++','-std=c++20','-O3','-march=native',str(source),'-o',str(t/name)],check=True)
    field.make(t)
    (t/'nil').touch()

def run(t,argv,inp,out):
    with (t/inp).open('rb')as f, (t/out).open('wb')as g:
        p=sp.run(list(map(str,[t/argv[0],*argv[1:]])),cwd=t,stdin=f,stdout=g,stderr=sp.PIPE,check=True)
    return p.stderr.decode().splitlines()

def geometry(t):
    data={}
    def stage(argv,inp,out):
        assert out not in data
        trace=run(t,argv,inp,out)
        data[out]=dict(argv=argv,input=inp,trace=trace,sha256=digest(t/out))
    def horizontal(n,d):
        b=f'b{n}-{d}'
        if b not in data: stage(['upper',n,3*n-d//2],'nil',b)
        return b
    for n in range(4,12):
        name=f'low{n}'
        stage(['small',n,5 if n==4 else 3*n-8],'nil',name)
        assert not (t/name).stat().st_size
    for v in (5,7):
        for a in range(23-v,30-v,2):
            for d in range(1,7):
                stage(['shore',d,v,a],'nil',f's{v}-{a}-{d}')
    for v,z,m,n,c,h in rows():
        if z==2:
            if m>5+(v-1)//2:continue
            if n==6 and h<=22 and c>24:
                m,n,c,h=n,m,h,c
            stage(['two',v,m,h],horizontal(m,c),f't{v}-{m}-{c}')
        elif v==5 and n>=5+z:
            cmd=['light',v,m,h,z]
            if z==0 and n==7 and h<=22:
                cmd=['last',z,n,horizontal(n,h),v]
            stage(cmd,horizontal(m,c),f'a{z}-{m}-{c}')
    for prefix,combined in [('s','ws'),('t','wt'),('a','all')]:
        with (t/combined).open('wb') as out:
            for name in sorted(data):
                if name.startswith(prefix):
                    with (t/name).open('rb')as f:shutil.copyfileobj(f,out)
    stage(['gauge'],'all','best2')
    return data

def finish(t,exe,w,m,o):
    n=live=nodes=0;deep=[]
    with (t/w).open() as f, (t/o).open() as g:
        for word,line in zip(f,g,strict=True):
            i,r,k,*tail=map(int,line.split())
            assert i==n and r>0
            n+=1;live+=r;nodes+=k
            if tail:
                msg=f'{i} {len(tail)} {word.strip()} '+' '.join(map(str,tail))+'\n'
                p=sp.run([str(exe),'1','60'],input=msg,text=True,capture_output=True,check=True)
                j,e,c,*rest=map(int,p.stdout.split())
                assert j==i and e==len(tail)
                deep.append(dict(row=i,masks=tail,nodes=c,retained=rest))
    return dict(words=n,roles=live,nodes=nodes,deep=deep,sha256={k:digest(t/k)for k in(w,m,o)})

batches=[('ws','ms','os'),('wt','mt','ot'),('best2','bestm','besto')]

def physical(t):
    results={}
    for w,m,o in batches:
        n,live=map(int,run(t,['mark'],w,m)[0].split())
        run(t,['field',1,20],m,o)
        row=finish(t,t/'field',w,m,o)
        assert n==row['words'] and live==row['roles']
        assert not any(r['retained']for r in row['deep'])
        results[w]=row
        print(w,n,live,row['nodes'],len(row['deep']),flush=True)
    return results

def drive(t,quick):
    make(t)
    table=geometry(t)
    assert table==json.loads((here/'geometry.json').read_text())
    if not quick: assert physical(t)==json.loads((here/'physical.json').read_text())

if __name__=='__main__':
    if not __debug__:raise ValueError('Run without -O')
    args=argparse.ArgumentParser()
    args.add_argument('--geometry',action='store_true')
    state=args.parse_args(); start=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp: drive(Path(tmp), state.geometry)
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('CPU_s',round(time.process_time()+sum(u[:2]),3),'wall_s',round(time.monotonic()-start,3),
          'peak_child_KiB',u.ru_maxrss)

"""Regenerate the intersection cores in external scratch space. Python 3.11+, GNU C++20."""
from counts import *
import argparse
def stamp(f):
    with f.open('rb') as g:return [f.stat().st_size,hashlib.file_digest(g,'sha256').hexdigest()]
def build(d,ptx=None,include=None):
    d.mkdir(exist_ok=True)
    for label,k in [('cluster','g'),('pack','p'),('scan','scan')]:
        cmd=['g++','-std=c++20','-O3','-march=native',D/(label+'.cpp'),'-o',d/k]
        if ptx and label=='scan':cmd+=['-DGPU','-I'+include,'-L/usr/lib/wsl/lib','-lcuda']
        subprocess.run(cmd,check=True)
def lock(d,k,ck,t,w,record,**other):
    info=dict(checked=ck,cpu_s=round(cpu()-t,4),wall_s=round(time.monotonic()-w,4),rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,**other)
    name=D/(k+'.json')
    if record:name.write_text(json.dumps(info,indent=2)+'\n')
    if name.exists():assert json.loads(name.read_text())['checked']==ck
    print(k,info,flush=True)
def setup(o):
    d=o.work;t=cpu();w=time.monotonic()
    if not o.compiled:build(d,o.ptx,o.include)
    payload=input_text(load())
    assert hashlib.sha256(payload).hexdigest()==json.loads((D/'counts.json').read_text())['checked']['input']
    (d/'inputs').write_bytes(payload)
    p=subprocess.run([d/'g',d,'10'],input=payload,stdout=subprocess.PIPE,check=True)
    ck={f:stamp(d/f)for f in ['inputs','25-10','26-10']}
    lock(d,'cluster',ck,t,w,o.record,stats=p.stdout.decode(),ptx=stamp(o.ptx)if o.ptx else None)
def run(o,k):
    d=o.work;t=cpu();w=time.monotonic()
    rows=(d/'inputs').read_bytes().splitlines(True)[-9:]
    if not o.pack:
        key=f'v{k}';cmd=[d/'scan',d/'25-10',d/'26-10',str(k),'1','226']+([o.ptx]if o.ptx else [])
        with (d/key).open('wb')as file:
            p=subprocess.run(cmd,input=b''.join(rows),stdout=file,stderr=subprocess.PIPE,timeout=o.timeout,check=True)
        stat=list(map(int,p.stderr.splitlines()[k].split()))
        ck=dict(output=stamp(d/key),all=stat[0],refined=stat[3:])
        assert ck['output'][0]==64*stat[4]
        lock(d,key,ck,t,w,o.record,visits=stat[1:3])
    else:
        key=f'v{k}-{o.pack}';raw=d/f'v{k}';assert stamp(raw)==json.loads((D/f'v{k}.json').read_text())['checked']['output']
        with raw.open('rb')as inp,(d/(key+'.txt')).open('wb')as out:
            p=subprocess.run([d/'p',str(o.pack),'97'],stdin=inp,stdout=out,stderr=subprocess.PIPE,check=True)
        a,b=p.stderr.decode().splitlines()
        ck=dict(output=stamp(d/(key+'.txt')),summary=list(map(int,a.split())),counts=b.strip())
        lock(d,key,ck,t,w,o.record)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('--ptx',type=Path)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--groups',default='012345678')
    p.add_argument('--pack',type=int,default=0)
    p.add_argument('--timeout',type=int,default=300)
    for key in ['record','setup','compiled']:p.add_argument('--'+key,action='store_true')
    o=p.parse_args();d=o.work
    if o.setup:setup(o)
    ck=json.loads((D/'cluster.json').read_text())['checked']
    for f in ck:assert stamp(d/f)==ck[f]
    for k in map(int,o.groups):run(o,k)


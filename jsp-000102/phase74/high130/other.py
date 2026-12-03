"""Full alternate sparse-bank GPU sweep. CPU-only mode can be very expensive."""
from control import *
def run(o,k):
    d=o.work;t=cpu();w=time.monotonic()
    b=d/f'b{k}';r=d/f'v{k}-215.txt'
    assert stamp(b)==ck(f'b{k}')['output'] and stamp(r)==ck(f'v{k}-215')['output']
    with r.open('rb')as f:
        p=subprocess.run([d/'other',b,o.ptx or '-', '512'],stdin=f,capture_output=True,check=True,timeout=o.timeout)
    n,z,low,*counts=map(int,p.stderr.split())
    miss=[list(map(int,i.split()))for i in p.stdout.splitlines()]
    assert n==ck(f't{k}')['rows'] and z==ck(f'b{k}')['stats'][3] and len(miss)==counts[-1]
    okey=dict(n=n,pairs=z,charges=counts,miss=miss)
    lock(d,f'o{k}',okey,t,w,o.record,match=low,ptx=stamp(o.ptx)if o.ptx else None)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('--ptx',type=Path)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--groups',default='012345678')
    p.add_argument('--timeout',type=int,default=700)
    for key in ['record','compile']:p.add_argument('--'+key,action='store_true')
    o=p.parse_args()
    if o.compile:
        cmd=['g++','-std=c++20','-O3','-march=native',D/'other.cpp','-o',o.work/'other']
        if o.ptx:cmd+=['-DFAR_GPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
        subprocess.run(cmd,check=True)
    for k in map(int,o.groups):run(o,k)


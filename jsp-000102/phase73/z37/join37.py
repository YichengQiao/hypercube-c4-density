from split import *
sys.path.insert(0,str(D.parent/'near246'))
from compare import code
def run(o):
    start=cpu();wall=time.monotonic()
    p=o.work
    checks={};times={};ptx={}
    for k in range(2):
        call=[p/f'judge{k}',p/'bank','350','cpu']
        cmd=['g++','-O3','-march=native','-std=c++20','-I'+str(J/'phase72/bulk'),'-x','c++','-','-o',call[0]]
        if o.ptx:
            name=['pass','other'][k]+'.ptx'
            call[-1]=o.ptx/name
            ptx[name]=digest(call[-1].read_bytes())
            cmd+=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
        subprocess.run(cmd,input=code(k).encode(),check=True)
        for i in o.kinds:
            src=p/f'stream{i}'
            with src.open('rb')as f:
                r=subprocess.check_output(call,stdin=f,timeout=o.seconds)
            lines=[list(map(int,v.split()))for v in r.splitlines()]
            assert [s[0]for s in lines]==list(range(len(lines)))
            m=[z[-3:]for z in lines]
            rec=dict(insha=digest(src.read_bytes()),tested=len(lines),outsha=digest(json.dumps(m).encode()),totals=list(map(sum,zip(*m))),missing=[j for j,x in enumerate(m)if x[-1]])
            print(i,k,str(rec)[:300],cpu()-start,flush=True)
            if not k:checks[i]=rec
            else:
                assert checks[i]==rec
                f=D/f'joined{i}.json'
                if o.record:f.write_text(json.dumps(dict(checked=rec,ptx=ptx,cumulative_cpu=cpu()-start,cumulative_wall=time.monotonic()-wall),indent=2)+'\n')
                else:assert json.loads(f.read_text())['checked']==rec
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--work',type=Path,required=True)
    a.add_argument('--ptx',type=Path)
    a.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    a.add_argument('--record',action='store_true')
    a.add_argument('--kinds',nargs='+',type=int,default=[2,0])
    a.add_argument('--seconds',type=int,default=1200)
    run(a.parse_args())

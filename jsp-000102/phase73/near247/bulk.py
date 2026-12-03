from far import *
def banks():
    pairs=sigs()
    for i,n in enumerate([132,131]):
        need={tuple(sorted(x[i]for x in p))for q,p in pairs}
        for row in read(J/f'phase64/census/atlas{n}.json.gz')['graphs']:
            if tuple(sorted(x.bit_count()for x in row[:6]))in need:
                yield row[:7]
A=J/'phase72/bulk'
def make():
    engine=(A.parent/'repeat/engine.hpp').read_text().replace('matching(g,g,28)>28','matching(g,g,27)>27').replace('+s<36','+s<37')
    common=(A/'common.hpp').read_text().split('\n',1)[1]
    common=common.replace('122','392').replace('all[spectrum', 'if(popcount(orbit[i][5])>=24)all[spectrum')
    common=common.replace('assert(b.size()==3375360);','assert(b.size()==3029760);b.resize(3375360);')
    common=common.replace('W H;G','W H;int extra;G')
    common=common.replace('for(int i=0;i<6;i++){\n     int k;', 'extra=popcount(q[0][5])+popcount(q[1][5])-36;assert(extra==0||extra==1);for(int i=0;i<6;i++){\n     int k;')
    common=common.replace('assert(k>=popcount','assert(k+extra*(i==5)==popcount')
    common=common.replace('popcount(H)==52','popcount(H)==51').replace('==264','==263').replace('id,21','id,21+p.extra')
    scan=(A/'scan.cpp').read_text().split('\n',1)[1]
    scan=scan.replace('43-best[i^1]','43+job.r[t[i].id].extra-best[i^1]').replace('x.cost<=21','x.cost<=21+job.r[q.id].extra')
    scan=scan.replace('int k=t[i].id;','int k=t[i].id;overall=43+job.r[k].extra;')
    return engine+'\n'+common+'\n'+scan
def prepare(w,gpu,inc):
    atlas=list(banks());assert len(atlas)==392
    (w/'atlas').write_text(''.join(' '.join(map(str,z))+'\n'for z in atlas))
    text=make();(w/'bulk.cpp').write_text(text)
    opt=['-DGPU','-I'+inc,'-L/usr/lib/wsl/lib','-lcuda'] if gpu else []
    exe=w/('gpu'if gpu else 'cpu')
    subprocess.run(['g++','-O3','-march=native','-std=c++20','-I'+str(A),w/'bulk.cpp',*opt,'-o',exe],check=True)
    return exe
def go(o):
    w=o.work;t=cpu()
    e=prepare(w,o.ptx,o.include)
    with o.input.open('rb')as f: inp=hashlib.file_digest(f,'sha256').hexdigest()
    with o.input.open('rb')as f, o.output.open('wb')as out:
        p=subprocess.run([e,w/'atlas','500',o.ptx or 'cpu'],stdin=f,stdout=out,stderr=subprocess.PIPE,timeout=o.time)
    diag=p.stderr.decode();print(diag);assert p.returncode==0
    z,clock,wall=diag.strip().split();cnt=[0]*10;bad={}
    for i,x in enumerate(o.output.open()):
        j,*a=map(int,x.split());assert j==i and len(a)==10
        for k,u in enumerate(a):cnt[k]+=u
        if a[-1]:bad[j]=a[-1]
    assert i+1==int(z)
    data=dict(rows=int(z),totals=cnt,exceptions=bad,input=inp,output=sha(o.output.read_bytes()),source=sha(make().encode()))
    rec=dict(checked=data,scan_cpu_s=float(clock),scan_wall_s=float(wall),cpu_s=cpu()-t,
             peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print({k:v for k,v in data.items()if k!='exceptions'},len(bad),rec['cpu_s'])
    if o.name:
        fn=D/o.name
        if o.record:fn.write_text(json.dumps(rec,indent=2)+'\n')
        assert json.loads(json.dumps(data))==json.loads(fn.read_text())['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('work','input','output'):p.add_argument(k,type=Path)
    p.add_argument('--ptx');p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--time',type=int,default=70);p.add_argument('--name')
    p.add_argument('--record',action='store_true')
    go(p.parse_args())

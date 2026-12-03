from bulk import *
def make2():
    text=(A/'alternative.cpp').read_text().replace('122','392')
    text=text.replace('for(G g:ims)tab','for(G g:ims)if(popcount(g[5])>=24)tab')
    text=text.replace('assert(b.size()==3375360);','assert(b.size()==3029760);b.resize(3375360);')
    text=text.replace('vector<W>H;', 'vector<W>H;vector<int>p;').replace('S q;for(int d=0;d<6;d++){cin','int lift=popcount(near[0][5])+popcount(near[1][5])-36;assert(lift==0||lift==1);p.push_back(lift); S q;for(int d=0;d<6;d++){cin')
    text=text.replace('q[d]>=popcount','q[d]+(d==5)*lift==popcount')
    text=text.replace('==52&&','==51&&').replace('==246);','==247);')
    text=text.replace('k,42-bound','k,42+lift-bound').replace('43-m','43+p[t[i].id]-m')
    return text.replace('a.n+b.n>43','a.n+b.n>43+p[k]').replace('.count>28','.count>27').replace('.count<=71','.count<=70+p[k]')
def run(o):
    t=cpu();w=o.work;exe=w/'other'
    key=read_json=lambda x:json.loads(x.read_bytes())
    first=read_json(D/'full.json')['checked']
    assert sha(o.input.read_bytes())==first['input']
    assert sha(o.primary.read_bytes())==first['output']
    words=''.join(' '.join(map(str,z))+'\n'for z in banks())
    (w/'atlas').write_text(words)
    src=make2().encode()
    opt=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda'] if o.ptx else []
    subprocess.run(['g++','-O3','-march=native','-std=c++20','-I'+str(A),'-x','c++','-',*opt,'-o',exe],input=src,check=True)
    with o.input.open('rb')as fp, o.output.open('wb')as fo:
        res=subprocess.run([exe,w/'atlas','500',o.ptx or 'cpu'],stdin=fp,stdout=fo,stderr=subprocess.PIPE,timeout=o.time,check=True)
    n,c,e=res.stderr.split();assert int(n)==first['rows'];bad=[]
    with o.primary.open()as p,o.output.open()as q:
        for i,(a,b) in enumerate(zip(p,q,strict=True)):
            aa=a.split();bb=b.split()
            assert len(bb)==4 and int(bb[0])==i and aa[-3:-1]==bb[1:3]
            if int(bb[3]):bad.append([i,int(bb[3])])
    assert i+1==int(n)
    data=dict(input=first['input'],output=sha(o.output.read_bytes()),source=sha(src),bad=bad)
    rec=dict(checked=data,scan_cpu_s=float(c),scan_wall_s=float(e),cpu_s=round(cpu()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(rec);p=D/'other.json'
    if o.record:p.write_text(json.dumps(rec,indent=2)+'\n')
    assert read_json(p)['checked']==data
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('work','input','output','primary'):p.add_argument(k,type=Path)
    p.add_argument('--ptx');p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--time',type=int,default=90)
    p.add_argument('--record',action='store_true')
    run(p.parse_args())

"""Change the order of unmatched sites through a translation of all six coordinates."""
import subprocess,tempfile,struct,pathlib
D=pathlib.Path(__file__).resolve().parent
def moved(v,n,k):
    return sum(1<<(i^k)for i in range(n)if v>>i & 1)
def translated(line,k=63):
    h,*g=map(int,line.split())
    assert h.bit_count()==12 and len(g)==18
    shifts=[(k%2**d)+((k>>(d+1))<<d)for d in range(6)]
    return ' '.join(map(str,[moved(h,64,k),*(moved(z,32,shifts[j%6])for j,z in enumerate(g[:12])),*g[12:]]))+'\n'
def compile_cpu(tmp):
    text=(D/'alternative.cpp').read_text()
    util=(D/'lower.cu').read_text().split('template<int d>',1)[1].split('extern "C"',1)[0]
    util=('template<int d>'+util).replace('__device__','').replace('__popc','popcount')
    text=text.replace('struct Filter{',util+'\nstruct Filter{')
    line='if(32-popcount(a)<=q.cap)fn(i,j);'
    assert line in text
    text=text.replace(line,'''if(32-popcount(a)>q.cap)continue;
         U g[6];for(int d=0;d<6;d++)g[d]=q.q[d]&b.b[j][d];
         int lo=32-q.cap;
         if(left<5,2,4,3,0,1>(g)<lo||left<4,2,1,5,0,3>(g)<lo||
            left<3,0,5,1,2,4>(g)<lo||left<2,1,5,4,3,0>(g)<lo)continue;
         fn(i,j);''')
    exe=pathlib.Path(tmp,'retry')
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',exe],input=text,text=True,check=True)
    return exe
def run(jobs,rows,bank,initial=63):
    todo=list(sorted(jobs))
    res=[]
    with tempfile.TemporaryDirectory()as t:
        exe=compile_cpu(t)
        for k in [initial,31,57,42,12,19,21,7]:
            if not todo:break
            req=''.join(translated(jobs[i],k)for i in todo)
            s=subprocess.run([exe,bank,'25','cpu'],input=req,text=True,check=True,capture_output=True,timeout=180)
            rem=[]
            for j,(i,v)in enumerate(zip(todo,s.stdout.splitlines(),strict=True)):
                a,b,c,d=map(int,v.split())
                assert j==a and (b,c)==tuple(rows[i][:2]),(i,v)
                if d:rem.append(i)
                else:res.append([i,b,c,k])
            todo=rem
    assert not todo,('unresolved',todo)
    return sorted(res)
def retry(rows,near,bank):
    if not rows:return []
    with near.open()as inp:
        jobs={i:v for i,v in enumerate(inp)if i in rows}
    assert jobs.keys()==rows.keys()
    return run(jobs,rows,bank)
def difficult(raw):
    return {i:(a,b,c)for i,(a,b,c)in enumerate(struct.iter_unpack('<3I',raw))if c}


from pricing import *
def load(path):return json.load(gzip.open(path))
def mirror(t,w):
    sp.run(['g++','-std=c++20','-O3',T/'mirror.cpp','-o',t/'mirror'],check=True)
    m=sp.check_output([t/'mirror'],input=(t/'reps').read_bytes())
    assert len(m)==2*len(w)
    z=[[i,ord(b)-48]for i,b in enumerate(m.splitlines())if b!=b'8']
    if '--record'in sys.argv:store(T/'mirror.gz',z)
    else:assert z==load(T/'mirror.gz')
    return z
def wave(t,a,b,cfg,limit):
    st=cpu();w=W(t);q=set(i for i,k in load(T/'mirror.gz'))
    for j in range(a,b):
        if cpu()-st>limit:break
        ids=[i for i in range(j*20000,min(len(w),(j+1)*20000)) if i not in q]
        stamp=cpu();row=work(t,w,ids,cfg)
        assert not (t/f'b{j}.gz').exists()
        store(t/f'b{j}.gz',dict(checked=row,cpu=cpu()-stamp))
        print(j,len(ids),len(row[-1]),cfg,round(cpu()-stamp,3),round(cpu()-st,3),flush=True)
if __name__=='__main__':
    assert __debug__
    t=Path(sys.argv[1]);op=sys.argv[2]
    if op=='mirror':print(len(mirror(t,W(t))))
    if op=='wave':wave(t,*map(int,sys.argv[3:5]),list(map(int,sys.argv[5:9])),float(sys.argv[9]))

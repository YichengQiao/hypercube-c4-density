"""Exhaust every residual v=9 chart. Save decoded outputs for scalar checks."""
from trial import *
import resource
B=D.parent/'vnine'
cfgs=[[90000,19,1,0],[160000,21,1,0],[800000,23,1,4],[2400000,21,3,4],[2600000,22,2,1],[2600000,23,0,0]]
def get(k):
    return json.load(gzip.open(D/f'wave{k}.gz'))['checked']
def residual(k):
    if not k:return json.load(gzip.open(B/'tail.json.gz'))
    return get(k-1)[-1]
def load():
    w=json.load(gzip.open(B/'geometry.json.gz'))['words']
    assert len(w)==75973 and all(v==9 and len(a)==17 for v,a in w[:-1])
    return w
def compile_scalar(t):
    s=(t/'plan.hpp').read_text()
    mark='if(merit>best.merit){best={width,merit,order,chosen};}'
    s=edit(s,mark,mark+'if(getenv("FIRST_FIT"))return best;')
    (t/'first.hpp').write_text(s)
    geo.cc(t,'scalar',edit((t/'gap.cpp').read_text(),'"plan.hpp"','"first.hpp"'))
def good(c,a):return len(a)==8 and a[-2:]==[0,1] and 0<=a[4]<c[0] and 0<=a[1]<=c[1]
def run(t,k,mode):
    st=geo.cpu(); rows=residual(k); w=load()
    assert 'CUBE48_EMIT_PLAN' not in os.environ
    assert rows==sorted(set(rows)) and rows[-1]<len(w)-1
    c=cfgs[k]
    data=[];todo=[];env=dict(os.environ,TWEAK=str(c[3]))
    env.pop('FIRST_FIT',None)
    if k<=2:env['FIRST_FIT']='1'
    exe='quick' if mode=='main' else 'scalar'
    if mode=='control':rows=rows[::max(1,len(rows)//64)]
    for p in range(0,len(rows),1024):
        js=rows[p:p+1024]
        b=''.join('17 '+' '.join(map(str,w[i][1]))+' 0\n' for i in js).encode()
        v=sp.check_output([t/exe,*map(str,c[:3])],input=b,env=env)
        for i,r in zip(js,v.splitlines(),strict=True):
            a=[]if r==b'x'else list(map(int,r.split()))
            if not good(c,a):todo.append(i)
            data.append([i,a])
        print(k,mode,len(data),len(todo),geo.cpu()-st,flush=True)
    if mode=='control':
        old=dict(get(k)[1])
        assert all(old[i]==a for i,a in data)
        return [len(data),geo.sha(json.dumps(data).encode())]
    x=[c,data,todo]
    if '--record'in sys.argv and mode=='main':
        payload=dict(checked=x,cpu=geo.cpu()-st,rss=resource.getrusage(-1).ru_maxrss)
        (D/f'wave{k}.gz').write_bytes(gzip.compress(json.dumps(payload).encode(),mtime=0))
    else:assert x==get(k)
def control(t):
    st=geo.cpu();a=[]
    for k in range(len(list(D.glob('wave*.gz')))):a.append(run(t,k,'control'))
    save('control',dict(checked=a,cpu=geo.cpu()-st))
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1])
    if sys.argv[2]=='compile':compile_scalar(t)
    elif sys.argv[2]=='control':control(t)
    else:run(t,int(sys.argv[2]),'scalar' if '--scalar'in sys.argv else 'main')

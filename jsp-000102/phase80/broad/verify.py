"""Native certificate for connectivity of every closest 15-edge chart at D=53."""
import tempfile,resource,json,hashlib,time,sys
from pathlib import Path
from itertools import combinations
import big,one,extra,trans,subprocess
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def cut(row):
    s=set(map(int,row.split()))
    pts=sorted({x for e in s for x in (e//8,e//8^(1<<(e%8)))})
    for m in range(1,5):
        for T in combinations(pts,m):
            a=set()
            for x in T:a^={8*(x&~(1<<i))+i for i in range(8)}
            if len(a^s)<len(s):return list(T)
    raise ValueError(row)
def run(p):
    def execute(prog,*args,stdin=''):
        z=subprocess.run([p/prog,*map(str,args)],input=stdin,capture_output=True,text=True,check=True)
        return z.stdout,z.stderr
    for f in ('peel','joint'):
        subprocess.run(['g++','-O3','-march=native','-std=c++20',big.here/(f+'.cpp'),'-o',p/f],check=True)
    lows=[0,7,12,15,16,21,24,25,30,31,34,35,36,41]
    # Sizes 1 through 4 follow from the pair bound directly.
    checks={}
    for n in range(5,14):
        raw,log=execute('peel',n,1+(7*n-lows[n])//2)
        checks[str(n)]=[dict(row=list(map(int,line.split())),cut=cut(line)) for line in raw.splitlines()]
    def parts(n,k=1):
        if not n:yield []
        for i in range(k,n+1):
            for z in parts(n-i,i):yield [i]+z
    assert [s for s in parts(15) if len(s)>1 and (14 in s or sum(lows[i]for i in s)<=53)]==[[1,14],[2,13],[3,12],[4,11]]
    big.build(p)
    ans=dict(shortened=checks,template=sha((big.root/'phase79/lights/local.cpp').read_text()),stages={})
    for n,c in [(12,23),(13,25),(14,26)]:
        raw,log=execute('peel',n,c)
        (p/str(n)).write_text(raw)
        depth=6 if n<14 else 12
        out,stats=execute('b',n,depth,stdin=raw)
        ans['stages'][str(n)]=dict(layers=[list(map(int,l.split()))for l in log.splitlines()],
            shapes=sha(raw),summary=list(map(int,stats.split())),masks=sha(out))
        if n==13:assert not out
        if n==12:
            words=[list(map(int,l.split()))for l in raw.splitlines()]
            tasks=[]
            for l in out.splitlines():
                i,t,m=map(int,l.split());basis=trans.find(words[i-1]);w=sum(basis)
                assert all(w&s for s in trans.stars) and w.bit_count()==12
                missing=sum(z for j,z in enumerate(basis)if m>>j&1)
                tasks.append(f'{w} {missing} {t}\n')
            results,log=execute('joint',stdin=''.join(tasks))
            assert results=='0\n'*len(tasks) and len(tasks)==57
            ans['joint']=len(tasks)
        if n==14:(p/'d14').write_text(out)
    one.run(p)
    out,stats=execute('one',6,stdin=(p/'rows').read_text())
    (p/'one.res').write_text(out)
    ans['one']=dict(counts=list(map(int,stats.split())),remaining=sha(out))
    extra.run(p)
    out,stats=execute('e',20,stdin=(p/'erows').read_text())
    assert not out
    ans['last']=list(map(int,stats.split()))
    return ans
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as path:res=run(Path(path))
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(wall=time.monotonic()-start,cpu=u.ru_utime+u.ru_stime+time.process_time(),peak_child_kib=u.ru_maxrss)
    if sys.argv[1:]==['--emit']:print(json.dumps(dict(checked=res,cost=cost),indent=2))
    else:
        assert not sys.argv[1:] and res==json.loads((big.here/'checked.json').read_text())['checked']
        print('verified',res['last'],cost)

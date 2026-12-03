from rows85 import *
import inspect
sys.path.insert(0,str(M))
import mid
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+u.ru_utime+u.ru_stime
def prepare(t,rows):
    cc=['g++','-O3','-std=c++20','-mpopcnt','-I',R]
    for exe,src in [
        ('seed',(R/'seed.cpp').read_text().replace('t<=12','t<=16')),
        ('join',(R/'inverse.cpp').read_text().replace('assert(thirteen || repair.size()<=25);','')),
        ('key',(M/'key.cpp').read_text().replace('55>','57>').replace('==55)','==57)'))
    ]:
        code=t/(exe+'.cpp');code.write_text(src)
        sp.run([*cc,code,'-o',t/exe],check=True)
    for d,n in [(28,11),(30,12)]:
        assert not sp.check_output([t/'seed',str(n),str(d)])
    for d,n in banks(rows):
        dest=t/f's{d}_{n}'
        print('seed',d,n,flush=True)
        with dest.open('wb')as f:sp.run([t/'seed',str(n),str(d)],stdout=f,check=True)
def geom(t,rows):
    # Here |A|=3, |P|=13 and |A triangle P| is forced to equal 16.
    # When the opposite shortest length is 16 this copy itself is shortest.
    # Its representation with empty vertical shore already suffices.
    assert [13,12,32,3,16,0,[0]] in rows
    keep=[r for r in rows if r[:5]!=[13,12,32,3,16] or r[5]==0]
    mid.groups=lambda _:keep
    one=inspect.getsource(mid.one)
    assert "if v==13" in one
    exec(one.replace("if v==13","if v==0"),vars(mid))
    mid.trial(t,list(range(1,14,2)))
def pack(t,rows):
    charts=[];trace=[]
    for key in sorted({tuple(r[:4]) for r in rows}):
        data=json.load(gzip.open(t/('_'.join(map(str,key))+'.gz')))
        trace.append([list(key),data])
        charts.extend((len(w),key[0],w)for name,*w in data if name=='word')
    charts.sort()
    raw=''.join(f'{v} {n} '+' '.join(map(str,w))+'\n'for n,v,w in charts)
    ids=list(map(int,sp.check_output([t/'key'],text=True,input=raw).split()))
    words=[[v,w]for j,((n,v,w),idx)in enumerate(zip(charts,ids,strict=True))if j==idx]
    print('charts',len(charts),Counter((v,n)for n,v,w in charts))
    print('words',len(words),Counter((v,len(w))for v,w in words))
    return dict(rows=rows,trace=trace,words=words)
def run(t):
    rows=groups(19)
    prepare(t,rows);geom(t,rows)
    return pack(t,rows)
if __name__=='__main__':
    assert __debug__
    st=cpu()
    with tempfile.TemporaryDirectory()as tmp:
        result=run(Path(tmp))
    assert result==json.load(gzip.open(D/'geometry.json.gz'))
    print('CPU seconds',round(cpu()-st,3))

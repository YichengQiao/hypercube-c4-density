"""Native all-profile exclusion of eleven crossing defects at D=55."""
from field83 import *
import rare,volume,balance,ten
from tempfile import TemporaryDirectory
from collections import Counter
sys.path.insert(0,str(P))
from replay import roots
def encode(x):return json.dumps(x).encode()
def read(p):return json.loads(gzip.decompress(p.read_bytes()))
def headers(t):
    paths=balance.order(t)+[t/'11_10_34_2.gz',t/'last.gz']
    meta=[]
    for path in paths:
        raw=gzip.decompress(path.read_bytes())
        trace=json.loads(raw)
        assert all(len(r)==16 for r in trace if r[0]=='word')
        meta.append([path.stem,hash(raw),[r for r in trace if r[0]!='word']])
    return meta
def geometry(t):
    roots(t);build(t);rare.seedgen(t)
    valid=prep(t,t,[11]);mid.groups=lambda _:valid
    mid.trial(t,[11],skip=False)
    use=[r for r in groups(15)if r[0]==11 and r[2]>32]
    assert all(r[1:4]==[10,34,2]for r in use)
    (t/'s10_2').write_bytes(sp.check_output([t/'seed','2','10']))
    rare.gen(t,sorted({r[4]for r in use}))
    assert len(use)==10 and all(r[4]>=9 for r in use)
    for p,name in ((False,'11_10_34_2.gz'),(True,'last.gz')):
        sliced=[r for r in use if (r[4]==9)==p]
        mid.groups=lambda _:sliced
        trace=mid.one(t,(11,10,34,2))
        (t/name).write_bytes(gzip.compress(encode(trace),mtime=0))
def verify(t,collect=False):
    allrows=[r for r in groups(15)if r[0]==11]
    if not collect:geometry(t);build_field(t)
    result=dict(rows=allrows,meta=headers(t),streams=[],batches=[])
    if collect:
        ws=read(t/'all.gz')+read(t/'rest.gz')
        stats,tail=read(t/'ten.gz')
    else:
        ws=volume.reduce(t,balance.order(t))
        stats,tail=ten.words(t)
    assert len(ws)==476453 and len(tail)==3300
    result['ten']=stats
    ws.extend(tail)
    plans=[(0,363415),(363415,476453),(476453,len(ws))]
    done=0
    for a,b in plans:
        assert done==a
        result['streams'].append([a,b,hash(encode(ws[a:b]))])
        for start in range(a,b,2500):
            words=ws[start:min(b,start+2500)]
            if collect:ans,remain=read(t/f'proof-{start}.gz')
            else:ans,remain=step(t,words)
            assert not remain and ans[0]==len(words)
            result['batches'].append([start,ans])
        done=b
    assert done==len(ws)
    print(len(ws),'classes',sum(x[1][1]for x in result['batches']),'masks')
    print('nodes',sum(q[2]for _,x in result['batches']for q in x[4:]))
    return result
if __name__=='__main__':
    if not __debug__ or sys.argv[1:]:raise ValueError('use python3 -B eleven.py')
    st=time.monotonic()
    with TemporaryDirectory()as tmp:
        assert verify(Path(tmp))==read(P/'eleven.gz')
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    a=resource.getrusage(resource.RUSAGE_SELF)
    print('CPU_s',round(time.process_time()+sum(u[:2]),3),'elapsed_s',round(time.monotonic()-st,3),'peak_self_KiB',a.ru_maxrss,'peak_child_KiB',u.ru_maxrss)

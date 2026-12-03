"""Read-only checks and optional CPU-only replay for two A facet cases."""
from pathlib import Path
import sys,tempfile,subprocess,json,resource,time,gzip,hashlib,struct
import argparse,itertools,shutil
here=Path(__file__).resolve().parent
J=here.parents[1]
previous=J/'phase80'/'facet'
sys.path.insert(0,str(previous))
from deficit import quotas
def sha(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def old(n):return json.loads((previous/(n+'.json')).read_bytes())['checked']
def run(path,*args):
    subprocess.run([str(a)for a in (sys.executable,'-B',path,*args)],check=True)
def prep(d):
    high=json.load(gzip.open(J/'phase64/census/atlas132.json.gz'))['graphs']
    with (d/'bank').open('w')as f:
        for g in high:print(*g[:7],file=f)
    with (d/'data').open('w')as f:
        for e,m,n in json.loads((J/'phase63/nextfaces/high-five.json').read_text()):
            print(*[m>>16*i&65535 for i in range(5)],file=f)
    for src,name in [('multi.cpp','mc'),('physical.cpp','physical')]:
        subprocess.run(['g++','-std=c++20','-O3','-march=native',str(previous/src),'-o',str(d/name)],check=True)
    run(previous/'deficit.py',d,'prep')
    a=d/'old';b=d/'hostsrc';a.mkdir()
    run(J/'phase74/far/build.py',a);(a/'f.ptx').touch()
    run(J/'phase78/facet/bounded.py',a,b)
    run(previous/'far.py',d,b,'prep','--host')
    run(previous/'simd.py',d,b)
def generation(d,t,k):
    with (d/'data').open('rb') as f,(t/'near.log').open('wb')as e:
        subprocess.run([d/'mc',d/'single','1',str(1<<k),t/'n'],stdin=f,stderr=e,check=True)
def solve(d,t,k):
    assert sha(d/'bank')==old('near')['bank'] and sha(d/'single')==old('deficient')['sha']
    q=quotas()[k]
    near=t/f'n{k}';text=(t/'near.log').read_text().strip()
    line=text.splitlines()[-1].split();N=int(line[3])
    assert int(line[0])==k and near.stat().st_size==56*N
    physical=list(map(int,subprocess.check_output([d/'physical',near,*map(str,q)]).split()))
    assert physical[0]==N
    with (t/'results').open('wb')as o,(t/'far.log').open('wb')as e:
        with subprocess.Popen([d/'simd',d/'bank','512','unused'],stdin=subprocess.PIPE,
                              stdout=o,stderr=e) as proc:
            with proc.stdin as dst, near.open('rb') as src:
                dst.write((' '.join(str(85-j)for j in q)+'\n').encode())
                shutil.copyfileobj(src,dst)
            if proc.wait(): raise RuntimeError((t/'far.log').read_text()[-1000:])
    totals=[0]*10;remaining=[]
    with (t/'results').open('rb')as f:
        for i,l in enumerate(f):
            id,*v=map(int,l.split());assert id==i and len(v)==10
            totals=[x+y for x,y in zip(totals,v)]
            if v[-1]:remaining.append(i)
        assert i+1==N
    tickets=[]
    with near.open('rb')as f:
        log=(t/'far.log').read_text().splitlines()
        pending=[]
        for r in log[1:-1]:
            if r.startswith('OPEN '):
                pending.append(list(map(int,r.split()[1:])));continue
            assert r.startswith('ROW ')and pending
            i=int(r[4:]); f.seek(56*i)
            a=list(struct.unpack('<Q12I',f.read(56)))
            tickets.extend([i,a,far]for far in pending)
            pending=[]
        assert not pending and len(tickets)==totals[-1]
    assert sorted({i for i,_,_ in tickets})==remaining
    return dict(q=q,near=text,near_sha=sha(near),physical=physical,bank=log[0],totals=totals,
                far_sha=sha(t/'results'),tickets=sorted(tickets))
def resources():
    s,c=(resource.getrusage(x)for x in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))
    return s.ru_stime+s.ru_utime+c.ru_stime+c.ru_utime,max(s.ru_maxrss,c.ru_maxrss)
def sample(d,t,k):
    """Check a scalar rerun against the full SIMD run at regular intervals."""
    select=[]
    batch=(' '.join(str(85-j)for j in quotas()[k])+'\n').encode()
    chunks=[batch]
    with (t/f'n{k}').open('rb') as f,(t/'results').open('rb')as r:
        for i,line in enumerate(r):
            if i%997:continue
            f.seek(56*i);chunks.append(f.read(56))
            n,values=line.split(b' ',1);assert int(n)==i
            select.append(values)
    r=subprocess.run([d/'host',d/'bank','512','unused'],input=b''.join(chunks),
                     capture_output=True,check=True)
    assert r.stdout==b''.join(str(i).encode()+b' '+v for i,v in enumerate(select))
    return dict(n=len(select),sha=hashlib.sha256(r.stdout).hexdigest())
def receipt(k):
    return json.loads((here/{3:'result.json',5:'result5.json'}[k]).read_bytes())['checked']
def ledger():
    from ledger import check as prior
    oldrows=prior()
    assert oldrows==old('ledger')
    pending=oldrows['pending'][:]
    from collections import Counter
    weights=Counter()
    for row in json.load(gzip.open(J/'phase64/census/atlas132.json.gz'))['graphs']:
        cols=set(itertools.permutations(v.bit_count()for v in row[:6]))
        mult,rest=divmod(row[6],len(cols))
        assert not rest
        for c in cols: weights[c]+=mult
    closed=[]
    for k in (3,5):
        a=receipt(k); q=quotas()[k]
        assert a['q']==q and sorted(q) in pending
        prefix=a['near'].splitlines()
        assert prefix[:3]==['2 66 37440','3 72 49920','4 17 6336'] and len(prefix)==5
        assert int(prefix[3].split()[0])==8594
        first,last=prefix[4].split(':')
        ident,matched,viable,n=map(int,first.split())
        assert ident==k and viable<=min(matched,n) and n==sum(map(int,last.split()))
        assert n==a['physical'][0] and 0<=a['physical'][1]<=n
        valid=[u for u in weights if tuple(85-x-y for x,y in zip(q,u)) in weights]
        mass=sum(weights[u]for u in valid)
        assert a['bank']==f'bank {len(valid)} {mass}'
        z=a['totals']
        assert len(z)==10 and z[0]==2*n*mass and z[0]>=z[1]>=z[2]
        assert z[3]<=z[0] and z[3]>=z[4]>=z[5]
        assert z[6]>=z[7]>=z[8]>=z[9]==len(a['tickets'])
        assert not a['tickets']
        closed.append(sorted(q)); pending.remove(sorted(q))
    # Record the exact directional alternatives for the two far sheets
    # when both small columns are still present. Use ascending near order.
    residual=[v for v in pending if v[:2]==[38,39]]
    assert len(residual)==1
    partners=[]
    for u in sorted(weights):
        v=tuple(85-x-y for x,y in zip(residual[0],u))
        if v in weights and u<=v:
            partners.append([list(u),list(v),weights[u],weights[v]])
    assert len(partners)==1
    return dict(closed=closed,pending=pending,far_sheets_for_38_39=partners)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--full',action='store_true')
    arg.add_argument('--case',choices=[3,5],type=int)
    a=arg.parse_args()
    if a.case is not None and not a.full:arg.error('--case requires --full')
    t=time.monotonic();u=resources()[0]
    summary=ledger()
    assert summary==json.loads((here/'ledger.json').read_bytes())
    if a.full:
        with tempfile.TemporaryDirectory()as tmp:
            d=Path(tmp);prep(d)
            for k in ([a.case]if a.case else [3,5]):
                with tempfile.TemporaryDirectory(dir=d)as task:
                    generation(d,Path(task),k)
                    assert solve(d,Path(task),k)==receipt(k)
                    assert sample(d,Path(task),k)==json.loads((here/'prep.json').read_bytes())['scalar'][str(k)]
                    print('Verified full case',k,flush=True)
    print(json.dumps(summary))
    print(json.dumps(dict(cpu_s=resources()[0]-u,wall_s=time.monotonic()-t,peak_kib=resources()[1])))

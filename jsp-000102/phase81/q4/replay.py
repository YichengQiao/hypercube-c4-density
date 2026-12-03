"""Check the Q4-index facet ledgers and optionally rebuild complete sweeps."""
from sweep import *
import importlib.util,argparse,tempfile
spec=importlib.util.spec_from_file_location('previous_sweeps',D.parent/'extra/replay.py')
previous=importlib.util.module_from_spec(spec)
spec.loader.exec_module(previous)
def prep(d,device):
    previous.prep(d)
    assert sha(d/'bank')==previous.old('near')['bank']
    assert sha(d/'single')==previous.old('deficient')['sha']
    build(d)
    subprocess.run(['g++','-std=c++20','-O3',here/'stats.cpp','-o',d/'stats'],check=True)
    if device:
        subprocess.run(['nvcc','-std=c++17','--ptx',d/'old/filter.cu','-o',d/'hostsrc/f.ptx'],check=True)
        previous.run(D/'far.py',d,d/'hostsrc','prep')
    return d/('pass'if device else 'simd'),d/'hostsrc/f.ptx'
def receipt(k):
    return json.load(gzip.open(here/f'r{k:02}.json.gz'))
def original(t,b):
    with (b/'data').open('rb')as f,(t/'repeat.log').open('wb')as e:
        subprocess.run(['/usr/bin/time','-v','-o',t/'repeattime',b/'mc',b/'single','16','16',t/'r'],stdin=f,stderr=e,check=True)
def compare0(t):
    a=receipt(0)['checked']
    assert (t/'repeat.log').read_text().strip()==a['near']
    assert sha(t/'r4')==a['near_sha']
    return dict(sha=a['near_sha'],cost=measure(t/'repeattime'))
def ledger():
    a=previous.ledger()
    assert a==json.loads((D.parent/'extra/ledger.json').read_bytes())
    assert previous.quotas()[4]==q
    assert a['pending'][0]==sorted(q) and all(v[1]>=40 for v in a['pending'][1:])
    assert a['far_sheets_for_38_39']==[[[22,23,23,22,21,21],[25,23,21,21,21,21],2048,6144]]
    comparison=json.loads((here/'comparison.json').read_text())
    assert comparison['legacy']['sha']==receipt(0)['checked']['near_sha']
    assert comparison['cpu_sha']==receipt(0)['checked']['sem_sha']
    counts=[]
    for i in range(16):
        r=receipt(i)['checked']
        assert r['id']==i
        log=r['near'].splitlines()
        assert log[:3]==['2 66 37440','3 72 49920','4 17 6336'] and len(log)==5
        roots,visits=map(int,log[3].split())
        assert roots==len(range(i,8594,16))
        x,y=log[4].split(':')
        k,good,leaves,n=map(int,x.split())
        assert k==4 and leaves<=min(good,n) and n==sum(map(int,y.split()))
        m,full=r['physical']
        assert n==m and 0<=full<=n
        t=r['totals']
        assert len(t)==8 and t[0]==16384*n and t[0]>=t[1] and t[0]>=t[2]>=t[3]
        assert t[4]>=t[5]>=t[6]>=t[7]==len(r['tickets'])
        assert not r['tickets']
        counts.append([roots,good,leaves,n,full,*t])
    return dict(closed=sorted(q),counts=list(map(sum,zip(*counts))),pending=a['pending'][1:])
def resources():
    table=[receipt(i)for i in range(16)]
    rows=[a[k]for a in table for k in ('near','far')]
    return dict(cpu_s=round(sum(a['cpu_s']for a in rows),3),
                stage_wall_s=round(sum(a['wall_s']for a in rows),3),
                matcher_wall_s=round(sum(a['far']['matcher_wall_s']for a in table),3),
                peak_kib=max(a['peak_kib']for a in rows))
if __name__=='__main__':
    if not __debug__:raise ValueError('Enable assertions')
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--full',action='store_true')
    arg.add_argument('--gpu',action='store_true')
    arg.add_argument('--index',type=int,choices=range(16))
    arg.add_argument('--original',action='store_true',help='Compare the original near sweep for shard 0')
    o=arg.parse_args()
    if not o.full and (o.gpu or o.index is not None or o.original):arg.error('Select --full')
    if o.original and o.index not in (0,None):arg.error('Select shard 0 for --original')
    z=ledger()
    assert z==json.loads((here/'ledger.json').read_bytes())
    print(json.dumps(z),flush=True)
    print('Recorded sweep resources',resources(),flush=True)
    if o.full:
        with tempfile.TemporaryDirectory()as tmp:
            d=Path(tmp);prog,kernel=prep(d,o.gpu)
            for i in ([o.index]if o.index is not None else range(16)):
                with tempfile.TemporaryDirectory(dir=d)as task:
                    t=Path(task);run(t,d,d,i,prog,kernel)
                    if o.original and i==0:
                        original(t,d);print(compare0(t))

"""Check the archive and every reported transfer. Optional larger replays."""
from pathlib import Path
import argparse,hashlib,json,gzip,tempfile,time,sys,subprocess
P=Path(__file__).resolve().parent
def sha(d):return hashlib.sha256(d).hexdigest()
def audit(d):
    j=json.loads((P/'full.json').read_bytes())['checked']
    counts=[s['counts'] for s in j['shards'].values()]
    assert set(j['shards'])==set(map(str,range(100)))
    assert sum(s[7][1]for s in counts)==12784
    distinct=j['distinct']
    assert distinct['short']['rows']==0
    keys={}
    for k in ['keep','move']:
        t=gzip.decompress((P/(k+'.gz')).read_bytes())
        assert sha(t)==distinct[k]['sha256']
        keys[k]=t.splitlines(keepends=True)
        assert len(keys[k])==distinct[k]['rows'] and keys[k]==sorted(set(keys[k]))
        (d/k).write_bytes(t)
    assert not set(keys['move']).intersection(keys['keep'])
    raw=gzip.decompress((P/'moves.txt.gz').read_bytes())
    assert sha(raw)==json.loads((P/'witness.json').read_bytes())['checked']['sha256']
    # Reconstruct odd squares as a bit vector in a separate physical ordering.
    incidence={}
    f=0
    for x in range(256):
        for i in range(8):
            if x>>i&1: continue
            for h in range(i):
                if x>>h&1:continue
                for v,k in [(x,i),(x,h),(x^(1<<h),i),(x^(1<<i),h)]:
                    e=8*v+k
                    incidence[e]=incidence.get(e,0) | (1<<f)
                f+=1
    assert f==1792 and len(incidence)==1024 and all(i.bit_count()==7 for i in incidence.values())
    def defect(w):
        s=0
        for e in w:s^=incidence[e]
        return s
    def test(line):
        a=list(map(int,line.split()));w=set(a)
        assert len(a)==len(w)==15
        S=defect(w)
        assert S.bit_count()==53 and max((S&incidence[e]).bit_count()for e in w)==4
        return w,S
    for line in keys['keep']:test(line)
    for line,shore in zip(keys['move'],raw.splitlines(),strict=True):
        w,S=test(line)
        low,*vs=map(int,shore.split())
        assert 0<=low<=2
        for x in vs:
            w^={8*(x&~(1<<i))+i for i in range(8)}
        assert len(w)==15 and S==defect(w)
        assert max((S&incidence[e]).bit_count()for e in w)==7-low
    j=json.loads((P/'judge.json').read_bytes())['checked']
    n=0
    for state in j['batches']:
        assert state['start']==n
        k=n+state['words']
        assert sha(b''.join(keys['keep'][n:k]))==state['input']
        n=k
    assert n==len(keys['keep'])==j['total'][0]
    assert j['total'][-1]==sum(v[1]for v in j['remaining'])
    print('Checked physical words, all transfer witnesses, terminal block input hashes.',j['total'])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--full',action='store_true');a.add_argument('--density',action='store_true')
    arg=a.parse_args()
    with tempfile.TemporaryDirectory()as t:
        start=time.process_time()
        audit(Path(t))
        print('Audit CPU seconds',time.process_time()-start)
        def go(file,*options):
            subprocess.run([sys.executable,'-B',P/(file+'.py'),t,*options],check=True)
        if arg.full:go('full','--seconds','1800')
        if arg.full or arg.density:
            go('witness')
            go('judge','--early','--seconds','600')


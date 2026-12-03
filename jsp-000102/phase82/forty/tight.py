"""Check tight-configuration reductions and optionally repeat the C++ sweeps."""
import argparse
from replay import *
import far,staged,tickets
KS='6232 5224 5242 5422 5233 5323 5332'.split()
def check_pair(rows):
    mx={}
    for s in rows:
        a,b,n,*h=map(int,s.split())
        assert n=={2:66,3:72,4:17,5:901,6:7}[a]
        assert sum(h)==n*{2:37440,3:49920,4:6336}[b]
        mx[a,b]=mx[b,a]=max(i+16 for i,t in enumerate(h) if t)
    possible=set()
    for z in ('2236','2245','2335'):
        for a,b,c,d in set(permutations(map(int,z))):
            if a!=int(z[-1]):continue
            if mx[a,b]+mx[c,d]>=38 and mx[a,c]+mx[b,d]>=40:
                possible.add(f'{a}{b}{c}{d}')
    assert set(KS)==possible
def data(k):return json.load(gzip.open(here/(k+'.json.gz')))
def check_stats(k,redo,directory):
    row=data(k);a=row['checked'];ticket=[]
    label=classify()
    assert len(a['far'])==8 and len(a['near'])==9
    r=list(map(int,a['near'][0].split()))
    assert r[0]==(7 if k=='6232'else 901)
    counts=[0]*7
    for i,(z,f)in enumerate(zip(a['near'][1:],a['far'],strict=True)):
        j,num,live,n=map(int,z.split());assert j==i and live<=min(num,n)
        assert not num or i in label['tight'][''.join(sorted(k))]
        for h,x in enumerate([num,live,n]):counts[h]+=x
        if not f:assert not n;continue
        v=f['totals'];assert f['physical'][0]==n and f['physical'][1]<=n
        w=label['spectra'][i]
        assert v[0]==2*n*sum(x+y for _,_,x,y in w['far'])
        assert len(v)==8 and v[0]>=v[1] and v[0]>=v[2]>=v[3] and v[4]>=v[5]>=v[6]>=v[7]==len(f['log'])
        for h,x in enumerate([f['physical'][1],*v[-3:]]):counts[3+h]+=x
        for x,y in f['log']:ticket.append([i,int(y.split()[1]),list(map(int,x.split()[1:]))])
    assert counts[0]<=r[3]
    assert [[a,b,d]for a,b,c,d,e in row['tickets']]==ticket
    if redo:
        assert tickets.fast(row['tickets'],directory)==[v for _,_,_,_,v in row['tickets']]
    for index,(_,_,g,f,v)in enumerate(row['tickets']):
        if redo and (redo==2 or index%191==0):assert tickets.bound([g,f])==v
        assert v==['initial'] or v[-1][0]=='nodes' or type(v[-1][0])==int and v[-1][1]<v[-1][0]
    return counts
def ledger(redo):
    assert classify()==json.loads((here/'ledger.json').read_bytes())
    check(json.loads((here/'result.json').read_bytes())['checked'])
    check_pair((here/'pairs.txt').read_text().splitlines())
    with tempfile.TemporaryDirectory()as d:
        return {k:check_stats(k,redo,Path(d))for k in KS}
def full(t,case,gpu,slow):
    p=importlib.util.spec_from_file_location('extra',D.parent/'extra/replay.py')
    m=importlib.util.module_from_spec(p);p.loader.exec_module(m);m.prep(t)
    src=t/'data'
    sp.run(['g++','-std=c++20','-O3','-march=native',here/'paired.cpp','-o',t/'p'],check=True)
    pairs=sp.check_output([t/'p',src],input=src.read_bytes())
    assert pairs.decode()==(here/'pairs.txt').read_text()
    if gpu:
        sp.run(['nvcc','-std=c++17','--ptx',t/'old/filter.cu','-o',t/'hostsrc/f.ptx'],check=True)
        m.run(D/'far.py',t,t/'hostsrc','prep')
    staged.build(t,not slow);far.prep_phys(t)
    for k in ([case] if case else KS):
        x=sp.check_output([t/('close'if slow else 'fast'),src,t/('p'+k),k],input=src.read_bytes())
        (t/('r'+k)).write_bytes(x)
        z=far.run(t,t,k,[t/'pass',t/'hostsrc/f.ptx'] if gpu else None)
        r=data(k)
        assert r['checked']==z and r['tickets']==tickets.extract(t,k,z)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    ap=argparse.ArgumentParser(description=__doc__)
    for v in ['full','gpu','slow','summary','python']:ap.add_argument('--'+v,action='store_true')
    ap.add_argument('--case',choices=KS)
    o=ap.parse_args()
    if not o.full and (o.gpu or o.case or o.slow):ap.error('Select --full')
    z=ledger(2 if o.python else not o.summary)
    assert z==json.loads((here/'tight.json').read_bytes())
    print(z)
    if o.full:
        with tempfile.TemporaryDirectory()as tmp:full(Path(tmp),o.case,o.gpu,o.slow)

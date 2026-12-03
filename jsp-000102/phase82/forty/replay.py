"""Check hole and spectrum tables. Use --full to repeat the (1,4,4,4) exclusion."""
from pathlib import Path
from itertools import combinations_with_replacement,permutations
from collections import Counter
import subprocess as sp,sys,tempfile,json,gzip,hashlib,importlib.util
here=Path(__file__).resolve().parent
J=here.parents[1]
D=J/'phase80/facet'
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def price(h):return min(32+4*h,40+h-h%2,48)
def classify():
    pending=json.loads((J/'phase81/q4/ledger.json').read_bytes())['pending']
    p=[q for q in pending if q[:2]==[38,40]]
    assert len(p)==8
    shapes=[(z,sum(map(price,z))-168)
            for z in combinations_with_replacement(range(14),4)
            if sum(z)==13 and sum(map(price,z))>=168]
    a=json.loads((J/'phase63/nextfaces/high-five.json').read_bytes())
    c={h:set()for h in range(1,7)}
    c[1].add((9,)*4);c[2].add((10,)*4)
    for e,m,n in a:
        v=tuple((m>>(16*j)&65535).bit_count()for j in range(5))
        for j,d in enumerate(v):
            h=16-d
            if h in (3,4,5,6) and sum(v)-d==price(h):
                c[h].update(permutations(v[:j]+v[j+1:]))
    tight={}
    for z,s in shapes:
        if s:continue
        r={(0,)*4}
        for h in z:
            r={tuple(sorted(x+y for x,y in zip(u,v))) for u in r for v in c[h]}
        tight[''.join(map(str,z))]=[i for i,v in enumerate(p)if tuple(v[2:])in r]
    assert tight['1444']==[5] and p[5]==[38,40,41,41,43,43]
    weights=Counter()
    for a in json.load(gzip.open(J/'phase64/census/atlas132.json.gz'))['graphs']:
        k=set(permutations(w.bit_count()for w in a[:6]))
        assert a[6]%len(k)==0
        for u in k:weights[u]+=a[6]//len(k)
    spectra=[]
    for v in p:
        alternatives=[]
        for u in sorted(weights):
            w=tuple(85-x-y for x,y in zip(u,v))
            if w in weights and u<=w:
                alternatives.append([list(u),list(w),weights[u],weights[w]])
        spectra.append(dict(q=v,far=alternatives))
    return dict(holes=[[list(z),g]for z,g in shapes],tight=tight,spectra=spectra)
def buildphys(t):
    c=(D/'physical.cpp').read_text().replace('k>=2&&k<=4','k==1||k==4')
    c=c.replace('36+2*k-m','(k==1?36:44)-m').replace('gap==goal[5]-38','gap==0')
    sp.run(['g++','-march=native','-std=c++20','-O3','-x','c++','-','-o',t/'phys'],input=c.encode(),check=True)
def result(t):
    counts=(t/'result').read_text().splitlines()
    physical=list(map(int,sp.check_output([t/'phys',t/'words','41','41','43','43','38','40']).split()))
    totals=[0]*10
    with (t/'far').open('rb')as f:
        for i,r in enumerate(f):
            j,*v=map(int,r.split());assert i==j and len(v)==10
            for k,x in enumerate(v):totals[k]+=x
    assert i+1==physical[0]
    log=(t/'log').read_text().splitlines()
    assert len(log)==2 and int(log[-1].split()[0])==physical[0] and log[0]=='bank 2 8192'
    assert (t/'words').stat().st_size==56*physical[0]
    return dict(near=counts,physical=physical,totals=totals,near_sha=sha(t/'words'),far_sha=sha(t/'far'))
def check(x):
    v=x['near'];assert len(v)==17
    for i,r in enumerate(v):
        a,b=r.split(':')
        j,*hist=map(int,a.split());assert i==j and len(hist)==6 and sum(hist)==16*272400
        good,size,roots,live,n=map(int,b.split())
        assert good==sum(hist[-2:])and live<=min(roots,n)
    assert n==x['physical'][0] and 0<=x['physical'][1]<=n
    z=x['totals'];assert z[0]==n*16384 and z[-1]==0 and z[6]>=z[7]>=z[8]>=0
    print(roots,live,n,*z[-3:])
def full(t):
    s=importlib.util.spec_from_file_location('previous',D.parent/'extra/replay.py')
    previous=importlib.util.module_from_spec(s);s.loader.exec_module(previous)
    previous.prep(t)
    buildphys(t)
    sp.run(['g++','-std=c++20','-O3','-march=native',here/'quad.cpp','-o',t/'q'],check=True)
    with (t/'data').open('rb')as f,(t/'result').open('wb')as o:
        sp.run([t/'q',t/'words'],stdin=f,stdout=o,check=True)
    with (t/'far').open('wb')as o,(t/'log').open('wb')as e:
        sp.run([t/'simd',t/'bank','1024','unused'],
               input=b'44 44 42 42 47 45\n'+(t/'words').read_bytes(),
               stdout=o,stderr=e,check=True)
    return result(t)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    assert classify()==json.loads((here/'ledger.json').read_bytes())
    r=json.loads((here/'result.json').read_bytes())['checked']
    check(r)
    if '--full'in sys.argv:
        with tempfile.TemporaryDirectory()as f:assert full(Path(f))==r

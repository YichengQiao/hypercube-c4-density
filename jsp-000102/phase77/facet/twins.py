"""Enumerate two 39 columns next to a 38 column, in the 247 side."""
from plan import *
from generate import code75,compile,lines
from pilot247 import graph
import time,hashlib,resource,subprocess
def sha(f):
    with f.open('rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime+time.process_time()
def marked(row,n):
    i=next(d for d,v in enumerate(row[:6]) if v.bit_count()==n)
    p=list(range(6));p[5],p[i]=i,5
    y=[sum(1<<p[j]for j in range(6)if x>>j&1)for x in range(64)]
    out=[0]*6
    for j,xs in enumerate(row[:6]):
       r=p[j]
       for b in range(32):
          if xs>>b&1:
           x=b%2**j+(b>>j<< (j+1))
           z=y[x]%2**r+(y[x]>>(r+1)<<r)
           out[r]|=1<<z
    assert out[5].bit_count()==n
    return out
def run(o,d):
    t=cpu()
    d.mkdir(exist_ok=True,parents=True)
    rows=json.loads((D/'plan.json').read_text())
    allowed=[r for r in rows if r['q'][:2]==[39,39]]
    assert not any(r['mid'] for r in allowed)
    refs=[r['q']for r in allowed]
    h,l,_=load()
    f=o/'0'
    ck=json.loads((J/'phase74/marked128/cores0.json').read_text())['checked']
    assert sha(f)==ck['stream'] and ck['rows'][0][5]==0
    low=[r[:6]for r in struct.iter_unpack('<7I',f.read_bytes())]
    high=[r[:6] for r in graph(132)if any(v.bit_count()==25 for v in r[:6])]
    assert len(high)==4 and len(low)==20115
    high130=[marked(r,25)for r in h if sum(v.bit_count()==19 for v in r[:6])>=2]
    assert all(all(v.bit_count()>=20 for v in r[:6])for r in l)
    assert len(high130)==1573
    exe=d/'near'
    compile(code75().split('int main(')[0]+(J/'phase75/near/k45.cpp').read_text(),exe)
    info=[]
    for k,x,y in [(6,low,high),(7,high130,[r[:6]for r in l])]:
        out=d/f'{k}.out'
        with out.open('wb')as f:
           z=subprocess.run([exe,str(k)],stdout=f,stderr=subprocess.PIPE,input=lines([x,y,refs]),check=True,timeout=70)
        a=list(map(int,z.stderr.split()))
        if k==7:assert a[1]==sum(r['high']for r in allowed)
        info.append(dict(counts=a,sha=sha(out)));print(info[-1],flush=True)
    name=D/'twins.json'
    r=dict(checked=info,cpu=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if '--record'in sys.argv:name.write_text(json.dumps(r,indent=1)+'\n')
    assert json.loads(name.read_text())['checked']==info
if __name__=='__main__':run(*map(Path,sys.argv[1:3]))

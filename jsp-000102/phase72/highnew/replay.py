"""Validate the ledger and small controls. --full recomputes every geometric count."""
from input import *
from collections import Counter
from math import factorial,prod
from functools import cache
import argparse,hashlib,subprocess,sys,tempfile
def read_rows():
    files=[];cases={}
    for f in D.glob("forced-*.json"):
        if f.name=="forced-1-3.json":continue
        _,start,end=f.stem.split("-");s,e=int(start),int(end)
        rec=json.loads(f.read_bytes())
        assert [r['id'] for r in rec['checked']]==list(range(s,e))
        for r in rec['checked']:
            assert r['id'] not in cases
            cases[r['id']]=r
        files.append((s,e,rec['cpu_s'],rec['peak_child_kib']))
    assert set(cases)==set(range(74))
    return sorted(files),cases
def summary(files,cases):
    F=Counter(tuple(sorted(w.bit_count()for w in g))for g in charts(131))
    S={v for t in F for v in itertools.permutations(t)}
    @cache
    def size(q):
        pairs=[v for v in S if tuple(85-i-j for i,j in zip(q,v))in S]
        trials=128*sum(prod(factorial(x)for x in Counter(v).values())*F[tuple(sorted(v))]for v in pairs)
        return len(pairs),trials
    N=list(near());assert len(N)==len(cases)
    for i,(h,q,t) in enumerate(N):
        r=cases[i]
        assert (r['spectra'],r['tests'])==size(tuple(q))
        assert h.bit_count()==12 and [count(s)for s in t]==[124,124]
        assert 0<=r['open']<=r['fit36']<=r['fit85']<=r['combinations']
        assert r['nodes']>=r['fit36']
    src=['phase69/near248/classes.json.gz','phase69/near248/catalogue.json.gz','phase64/census/atlas131.json.gz']
    digests={k:hashlib.sha256((J/k).read_bytes()).hexdigest()for k in src}
    fields=['tests','spectra','possible','combinations','fit85','fit36','nodes','open']
    return dict(sources=digests,rows=len(cases),stats={k:sum(r[k] for r in cases.values())for k in fields},
                active=[r['id'] for r in cases.values()if r['open']],cpu_s=round(sum(f[2] for f in files),3),
                peak_kib=max(f[3]for f in files),ranges=[[a,b]for a,b,*_ in files])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');p.add_argument('--record',action='store_true')
    a=p.parse_args();files,cases=read_rows();out=summary(files,cases)
    with tempfile.TemporaryDirectory()as d:
        exe=Path(d)/'checks'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'force_control.cpp','-o',exe],check=True)
        subprocess.run([exe],check=True)
    if a.full:
        for s,e,*_ in files:
            subprocess.run([sys.executable,'-B',D/'forced.py','--start',str(s),'--stop',str(e)],check=True)
    f=D/'summary.json'
    if a.record:f.write_text(json.dumps(out,indent=2)+'\n')
    else:assert json.loads(f.read_bytes())==out
    print(out)


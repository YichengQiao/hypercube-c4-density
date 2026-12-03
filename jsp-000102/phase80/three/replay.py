"""Reconstruct the upper supports, projected charts and all physical role tests."""
import hashlib
import json
import resource
import subprocess as sp
import sys
import tempfile
import time
from pathlib import Path

here = Path(__file__).resolve().parent
checks = here.parents[1]/'phase80/connected'
sys.path.insert(0,str(checks))
import field

def digest(f):
    h=hashlib.sha256()
    with f.open('rb') as inp:
        for block in iter(lambda: inp.read(65536),b''): h.update(block)
    return h.hexdigest()

def summarize(t):
    def lines(k):
        return [list(map(int,l.split())) for l in (t/k).read_text().splitlines()]
    u=lines('ls1')
    geometry=lines('ls2')
    words,roles=lines('ls3')[0]
    assert u[-1][-1]==geometry[0][0] and words==geometry[0][2]
    tests=total=visits=remaining=0
    with (t/'o').open() as f:
        for line in f:
            i,n,v,*tail=map(int,line.split())
            assert i==tests and n>0
            tests+=1
            total+=n
            visits+=v
            remaining+=len(tail)
    assert tests==words and total==roles
    return dict(upper=u,geometry=geometry,words=words,roles=roles,nodes=visits,
                retained=remaining,sha256={k:digest(t/k)for k in ['bb','ww','mk','o']})

def main():
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        for s,exe in [(here/'upper.cpp','u'),(here/'all.cpp','g'),(checks/'mark.cpp','m')]:
            sp.run(['g++','-std=c++20','-march=native','-O3',str(s),'-o',str(t/exe)],check=True)
        field.make(t)
        (t/'nil').touch()
        for si,(exe,inp,out) in enumerate([('u','nil','bb'),('g','bb','ww'),
                                           ('m','ww','mk'),('field 1 20','mk','o')],1):
            with (t/inp).open('rb') as inf, (t/out).open('wb') as outf, (t/f'ls{si}').open('wb') as err:
                sp.run(('./'+exe).split(),cwd=t,check=True,stdin=inf,stdout=outf,stderr=err)
        result=summarize(t)
    assert result['retained']==0
    assert json.loads((here/'checked.json').read_text())==result
    print(json.dumps(result,sort_keys=True))
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('CPU_s',round(time.process_time()+sum(usage[:2]),3),'wall_s',round(time.monotonic()-start,3),'peak_child_KiB',usage.ru_maxrss)

if __name__=='__main__': main()

"""Complete three-edit facet census and propagation."""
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

def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as inp:
        for block in iter(lambda: inp.read(65536),b''): h.update(block)
    return h.hexdigest()

def summarize(t):
    def lines(name):
        return [list(map(int,l.split())) for l in (t/name).read_text().splitlines()]
    u=lines('sg')
    geometry=lines('sc')
    words,roles=lines('sm')[0]
    assert sum(s[-1]for s in geometry)==words
    tests=total=visits=remaining=0
    regions=[]
    pending=[]
    with (t/'o').open() as f:
        for split,upper,place,positive,selected in geometry:
            nodes=live=nr=0
            for _ in range(selected):
                i,n,v,*tail=map(int,next(f).split())
                assert i==tests and n>0
                tests+=1
                live+=n
                nodes+=v
                nr+=len(tail)
                if tail: pending.append((i,tail))
            total+=live
            visits+=nodes
            remaining+=nr
            regions.append(dict(split=[split,44-split],upper=upper,placed=place,
                       positive=positive,words=selected,roles=live,nodes=nodes,retained=nr))
        assert f.read()==''
    assert tests==words and total==roles
    return dict(upper=u,by_split=regions,words=words,roles=roles,nodes=visits,
                retained20=remaining,deep=finish(t,pending),sha256={k:digest(t/k)for k in ['b','w','m','o']})

def finish(t,pending):
    W=(t/'w').read_text().splitlines()
    result=[]
    for i,tail in pending:
        query=f"{i} {len(tail)} {W[i]} "+' '.join(map(str,tail))+'\n'
        proc=sp.run([str(t/'field'),'1','60'],input=query,text=True,check=True,capture_output=True)
        row,n,v,*rest=map(int,proc.stdout.split())
        assert i==row and len(tail)==n and not rest
        result.append(dict(row=i,masks=tail,word=list(map(int,W[i].split())),
                           nodes=v,retained60=rest))
    return result

def main():
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        for s,exe in [(here/'upper.cpp','up'),(here/'copy.cpp','copy'),(checks/'mark.cpp','mark')]:
            sp.run(['g++','-std=c++20','-march=native','-O3',str(s),'-o',str(t/exe)],check=True)
        field.make(t)
        (t/'nil').touch()
        for exe,inp,out,log in [('up','nil','b','sg'),('copy','b','w','sc'),
                                ('mark','w','m','sm'),('field 1 20','m','o','so')]:
            with (t/inp).open('rb') as inf, (t/out).open('wb') as outf, (t/log).open('wb') as err:
                sp.run(('./'+exe).split(),cwd=t,check=True,stdin=inf,stdout=outf,stderr=err)
        result=summarize(t)
    assert all(not e['retained60'] for e in result['deep'])
    assert json.loads((here/'checked.json').read_text())==result
    print(json.dumps(result,sort_keys=True))
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('CPU_s',round(time.process_time()+sum(usage[:2]),3),'wall_s',round(time.monotonic()-start,3),'peak_child_KiB',usage.ru_maxrss)

if __name__=='__main__': main()

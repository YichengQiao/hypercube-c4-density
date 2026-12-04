from pathlib import Path
from collections import Counter
import gzip,json,sys,tempfile,hashlib,subprocess,resource,time
P=Path(__file__).resolve().parent
def cpu():
 s=resource.getrusage(resource.RUSAGE_CHILDREN)
 return time.process_time()+s.ru_utime+s.ru_stime
def run(k,d):
 t=cpu()
 src='#include<bits/stdc++.h>\nusing namespace std;using U=uint32_t;using Graph=array<U,16>;\n'
 src+=(P.parents[1]/'phase89/facet/column.inc').read_text().split('struct High{')[0]+'}\n'
 src+=(P/'sets.cpp').read_text()
 path=d/'sets'
 subprocess.run(['g++','-march=native','-O3','-std=c++20','-x','c++','-','-o',path],input=src.encode(),check=True)
 src_=gzip.decompress((P/f'pairs{k}.gz').read_bytes())
 assert hashlib.sha256(src_).hexdigest()==json.loads((P/f'reverse{k}.json').read_text())['checked']['sha']
 res=subprocess.run([path],input=src_,capture_output=True,check=True)
 hist=Counter();tot=Counter();num=0
 for r in res.stdout.splitlines():
    i,n,j,a,b,c,h,*joins=map(int,r.split())
    assert len(joins)<=h and h<=len(joins)*j and n%j==0
    hist[(a,b,c)]+=len(joins);num+=1
    tot[a]+=1
 print(num,tot,sum(hist.values()),hist,len(res.stdout),cpu()-t)
 check=dict(src=hashlib.sha256(src.encode()).hexdigest(),pairs=sorted([list(v)for v in tot.items()]),
            types=sorted([list(i)+[n]for i,n in hist.items()]),sha=hashlib.sha256(res.stdout).hexdigest())
 file=P/f'sets{k}.gz';f=P/f'sets{k}.json'
 if '--record'in sys.argv:
    file.write_bytes(gzip.compress(res.stdout,mtime=0))
    f.write_text(json.dumps(dict(checked=check,cpu=cpu()-t),indent=2)+'\n')
 else:assert gzip.decompress(file.read_bytes())==res.stdout and json.loads(f.read_text())['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))

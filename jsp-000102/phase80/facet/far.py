from generate import *
import os
def build(d,g):
 inc=os.environ.get('CUDA_INC','/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
 v=(g/'common.hpp').read_text().replace('W holes;if(!(cin>>holes))return false;', 'W holes;if(!cin.read((char*)&holes,8)){assert(!cin.gcount());return false;}')
 v=v.replace("for(auto &w:s)cin>>w;","cin.read((char*)s.data(),24);")
 v=v.replace("int k;cin>>k;", "int k=85-req[i];").replace("==263","==264").replace("Row p;","Row p;p.req=db.req;")
 p=(g/'scan.cpp').read_text().replace('#include "common.hpp"',v)
 p=p.replace("int id=0;", "int id=0;assert(cin.get()=='\\n');")
 build=d/'scan.cpp';build.write_text(p)
 for name,flags in [('host',[]),('pass',['-DGPU','-I'+inc,'-L/usr/lib/wsl/lib','-lcuda'])]:
    if '--host'in sys.argv and name=='pass':continue
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(g),str(build),*flags,'-o',str(d/name)],check=True)
def scan(d,g,i):
 t=cpu();w=time.monotonic()
 a=json.loads((D/'near.json').read_text())['checked']
 assert sha(d/'bank')==a['bank']
 if i>=10:
    if i==10: ref=json.loads((D/f'def{i-10}.json').read_text())['checked']
    else:
       rr=[json.loads(p.read_text())['checked']['rows']for p in D.glob('multi*.json')]
       ref=next(row[str(i-10)]for row in rr if str(i-10)in row)
    a['sha']={i:ref['sha']};a['q']={i:ref['q']}
 name=d/f'near{i}';assert sha(name)==a['sha'][i]
 head=(' '.join(str(85-k)for k in a['q'][i])+'\n').encode()
 size=name.stat().st_size;assert not size%56
 pilot='--pilot'in sys.argv
 host='--host'in sys.argv
 key=('cpu'if host else 'far')+str(i)+('_pilot' if pilot else '')
 n=size//56
 if pilot:n=min(n,1500)
 out=d/key;err=d/(key+'.log')
 with out.open('wb') as f, err.open('wb')as s:
    inp=head+name.read_bytes()[:56*n]
    subprocess.run([d/('simd' if host and '--simd' in sys.argv else 'host' if host else 'pass'),d/'bank','512',g/'f.ptx'],input=inp,stdout=f,stderr=s,timeout=int(os.environ.get('CAP_SECONDS',180)),check=True)
 totals=[0]*10;left=[];best=None
 with err.open()as s:
    bank=next(s).strip();assert bank.startswith('bank ')
 with out.open()as f:
    k=0
    for row in f:
        z=list(map(int,row.split()))
        assert len(z)==11 and z[0]==k
        if z[-1]:left.append(k)
        totals=[x+y for x,y in zip(totals,z[1:])]
        if best is None or z[-2]>best[-2]:best=z
        k+=1
 assert k==n
 print(i,n,totals,bank,cpu()-t,flush=True)
 save(key,dict(bank=bank,n=n,totals=totals,left=left,best=best,sha=sha(out)),t,w)
if __name__=='__main__':
 d,g=map(Path,sys.argv[1:3])
 if sys.argv[3]=='prep':build(d,g)
 else:scan(d,g,int(sys.argv[3]))


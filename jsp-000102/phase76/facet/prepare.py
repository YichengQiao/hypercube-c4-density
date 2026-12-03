from sizes import *
import hashlib,subprocess,json,gzip
J=P.parents[1]
def sha(f):
    with open(f,'rb')as s:return hashlib.file_digest(s,'sha256').hexdigest()
def build(d):
    d.mkdir(exist_ok=True,parents=True)
    src=(B/'merge.cpp').read_text().split('int main(int ac')[0]
    f=(B/'trees.hpp').read_text().replace('-10)/2;assert(slack==1||slack==2);','-12)/2;assert(slack>0);')
    f=f.replace('int k=slack==2?b:b-2;', 'int k=slack+b;')
    f=f.split('for(int i=0;i<k;i++){')[0]+"""for(unsigned subset=1;subset<(1u<<k);subset++)if(popcount(subset)==b){
      W z=0;for(int i=0;i<k;i++)if((subset>>i)&1)z|=bin[i];out.push_back(z);
    }
    return out;}"""
    src=src.replace('#include "trees.hpp"',f)+(P/'cases.h').read_text()
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(B),'-x','c++','-','-o',d/'cases'],input=src.encode(),check=True)
    with (d/'bank').open('w')as s:
        for n in [131,132]:
            for g in json.load(gzip.open(J/f'phase64/census/atlas{n}.json.gz'))['graphs']:print(*g[:7],file=s)
def make(work,d,k,bound,b):
    f=work/f'{k}.out'
    data=json.loads((J/'phase75/near/k45.json').read_text())['checked'][k-4]
    assert sha(f)==data['sha']
    out=d/f'cases{k}'
    with f.open()as s,out.open('w')as t:
        r=subprocess.run([d/'cases',str(bound),str(b)],stdin=s,stdout=t,stderr=subprocess.PIPE,check=True)
    print(r.stderr,sha(out),flush=True)
if __name__=='__main__':
    w,d=map(Path,sys.argv[1:3])
    build(d)
    for k in [4,5]:make(w,d,k,*map(int,sys.argv[3:]))

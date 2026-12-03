from six import *
def main(o):
    t=cpu();g,b=masks()
    prev=read(D/'six.json.gz')['proofs']
    payload=[]
    def put(rs):
        payload.append(str(len(rs)))
        payload.extend(' '.join(map(str,x))for x in rs)
    A=[]
    for h,z in g.items():
        _,_,v=instance(h,z)
        for word in prev[str(h)]['words']:
            a=int(word,16)
            A.append(pack({i for i in v.values()if a>>i&1},v,h))
    put(A);put([r[:6]for r in read(J/'phase64/census/atlas132.json.gz')['graphs']if 25 in [v.bit_count()for v in r[:6]]]);put(b)
    src=(D/'pair.cpp').read_text().replace('int main(){','#include "export.hpp"\nint main(){ios::sync_with_stdio(false);')
    src=src.replace('fit++;','{each(a,b);fit++;}').replace('cout<<tests','cerr<<tests')
    with tempfile.TemporaryDirectory()as tmp:
        w=Path(tmp)
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-I'+str(D),'-DSTEP='+str(o.step),'-x','c++','-','-o',w/'solve'],input=src.encode(),check=True)
        with o.output.open('wb')as out:
            r=subprocess.run([w/'solve'],input=('\n'.join(payload)+'\n').encode(),timeout=75,stdout=out,stderr=subprocess.PIPE,check=True)
    pairs=[list(map(int,v.split()))for v in r.stderr.splitlines()]
    assert pairs==read(D/'six.json.gz')['checked']['rows']
    with o.output.open('rb')as f:
        digest=hashlib.file_digest(f,'sha256').hexdigest()
    print(o.step,o.output.stat().st_size,digest,cpu()-t)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path)
    p.add_argument('--step',type=int,default=1)
    main(p.parse_args())


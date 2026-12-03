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
    src=(D/'pair.cpp').read_text().replace('int main(){','#include "joins.hpp"\nint main(){')
    src=src.replace('fit++;','{instance(a,b);fit++;}').rstrip()[:-1]+'cerr<<seen<<" "<<::full<<" "<<fit37<<" "<<jobs<<" "<<largest<<" "<<over<<endl;}'
    with tempfile.TemporaryDirectory()as tmp:
        w=Path(tmp)
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-I'+str(D),'-x','c++','-','-o',w/'solve'],input=src.encode(),check=True)
        r=subprocess.run([w/'solve'],input=('\n'.join(payload)+'\n').encode(),timeout=12,capture_output=True,check=True)
    vals=list(map(int,r.stderr.split()));print(vals,cpu()-t)
    f=D/'joins.json'
    if o:f.write_text(json.dumps(dict(checked=vals,cpu_s=round(cpu()-t,3)),indent=2)+'\n')
    assert vals==json.loads(f.read_text())['checked']
if __name__=='__main__':main('--record'in sys.argv)


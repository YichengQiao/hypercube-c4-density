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
    frame=(D/'export.hpp').read_text().split('long cases=',1)[0].replace('struct Visit {','struct Visit { vector<W> emitted;').replace('   cout<<holes;','   emitted.push_back(picked);return;cout<<holes;')
    src=(D/'pair.cpp').read_text().replace('int main(){',frame+'\n#include "cover.hpp"\nint main(int argc,char**argv){inFile.open(argv[1]);')
    src=src.replace('fit++;','{each(a,b);fit++;}').rstrip()[:-1]+ 'string tail;assert(!(inFile>>tail));cerr<<linked<<" "<<max36<<" "<<max37<<" "<<exact36<<endl;}'
    with tempfile.TemporaryDirectory()as tmp:
        w=Path(tmp)
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-I'+str(D),'-x','c++','-','-o',w/'solve'],input=src.encode(),check=True)
        r=subprocess.run([w/'solve',o.input],input=('\n'.join(payload)+'\n').encode(),timeout=32,capture_output=True,check=True)
    pairs=[list(map(int,v.split()))for v in r.stdout.splitlines()]
    assert pairs==read(D/'six.json.gz')['checked']['rows']
    with o.input.open('rb')as f:digest=hashlib.file_digest(f,'sha256').hexdigest()
    validation=list(map(int,r.stderr.split()))
    assert digest==json.loads((D/'full.json').read_text())['checked']['input']
    data=dict(input=digest,counts=validation)
    print(validation,cpu()-t)
    fn=D/'cover.json'
    if o.record:fn.write_text(json.dumps(dict(checked=data,cpu_s=round(cpu()-t,3)),indent=2)+'\n')
    assert json.loads(fn.read_text())['checked']==data
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('--record',action='store_true')
    main(p.parse_args())


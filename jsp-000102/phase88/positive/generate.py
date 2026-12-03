"""Optional source of the small input samples, using the phase-83 low bank."""
from pathlib import Path
import sys,hashlib,json,subprocess,tempfile,gzip,resource,time
P=Path(__file__).resolve().parent
J=P.parents[1]
sys.path.insert(0,str(J/"phase83/loose"))
import five
def build(d):
    s=five.roots.code().split("int main(")[0]
    s+=(J/'phase74/both/children.cpp').read_text().split("struct E{")[0].replace('cap==27','cap==26')
    s=s[:s.index('W require(G')] + s[s.index('pair<int,W> compute(A'):]
    z=(J/'phase83/loose/five.cpp').read_text()
    s+=z.replace('must(needs(g))','must(G{})').replace('if((k&~(a.flags&b.flags))!=0)return;','').replace('emit(a,b,q,physical(sites));','emit(a,b,q,physical(sites));if(accumulate(nums,nums+27,0L)==64)exit(0);')
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',d/'solve'],input=s.encode(),check=True)
def sample(d,k,bank):
    inp=five.payload(101,k)
    def limit():resource.setrlimit(resource.RLIMIT_CPU,(38,38))
    raw=subprocess.check_output([d/'solve',bank,'1','24'],input=inp,preexec_fn=limit)
    f=P/f'sample{k}.gz'
    assert raw and len(raw)%56==0
    if '--record'in sys.argv:f.write_bytes(gzip.compress(raw,mtime=0))
    else:assert gzip.decompress(f.read_bytes())==raw
    print(k,len(raw)//56,hashlib.sha256(raw).hexdigest(),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    bank=Path(sys.argv[1])
    assert hashlib.sha256(bank.read_bytes()).hexdigest()==json.loads((J/'phase83/loose/101bank.json').read_bytes())['checked']['sha']
    with tempfile.TemporaryDirectory()as t:
        build(Path(t))
        for k in (4,6):sample(Path(t),k,bank)

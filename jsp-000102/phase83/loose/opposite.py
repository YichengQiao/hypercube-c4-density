"""Test selected mandatory subgraphs against the complete opposite domains."""
from prisms import *
import tempfile
def build(d):
    b=root/'phase74/direct'
    s=(b/'merge.cpp').read_text().split('int main(int ac')[0]
    s=s.replace('#include "trees.hpp"',(b/'trees.hpp').read_text().replace('-10)/2','-12)/2'))
    s+=(here/'forest.cpp').read_text()
    sp.run(['g++','-std=c++20','-O3','-march=native','-I'+str(b),'-x','c++','-','-o',d/'grow'],input=s.encode(),check=True)
    s=(root/'phase80/facet/physical.cpp').read_text()
    s=s.replace('ac==8','ac==9').replace('int gap=0;', '''assert(std::popcount(uint32_t(holes))==atoi(av[8]));
    n++;continue;int gap=0;''').replace('d>=4','d==5')
    sp.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',d/'physical'],input=s.encode(),check=True)
def run(d,s,t,k,gpu=None):
    label=json.loads((root/'phase82/forty/ledger.json').read_bytes())['spectra'][k]
    q=label['q'][1:]+[38]; f=d/f'n{t}-{k}-1'
    assert cores.seal(f)==json.loads((here/(f.name+'.json')).read_bytes())['checked']['sha']
    a=cores.cpu();w=time.monotonic()
    forest=[]
    if (t,k)in [(101,7),(101,2)]or t>=102:
        raw=f.read_bytes();f=d/'expanded';f.write_bytes(sp.check_output([d/'grow'],input=raw))
        forest=[cores.seal(f)]
    phys=list(map(int,sp.check_output([d/'physical',f,*map(str,q),str(5+(t>=102))]).split()))
    nfar=sum(x+y for _,_,x,y in label['far'])
    if not phys[0]:return
    args=[s/'simd',s/'bank','512','unused']if not gpu else[gpu[0],s/'bank','128',gpu[1]]
    x=sp.run(args,input=(' '.join(str(85-j)for j in q)+'\n').encode()+f.read_bytes(),check=True,capture_output=True)
    hdr,*rows,end=x.stderr.decode().splitlines(); assert hdr==f"bank {2*len(label['far'])} {nfar}"
    assert int(end.split()[0])==phys[0]
    h=hashlib.sha256();counts=[0]*8
    for i,l in enumerate(x.stdout.splitlines()):
        j,*v=map(int,l.split());assert j==i
        r=v[:1]+v[2:4]+v[5:];h.update(str(r).encode())
        counts=[y+z for y,z in zip(counts,r,strict=True)]
    assert i+1==phys[0] and counts[0]==2*nfar*phys[0] and counts[-1]*2==len(rows)
    logs=sorted([a,b]for a,b in zip(rows[::2],rows[1::2],strict=True))
    z=dict(checked=dict(physical=phys,sha=h.hexdigest(),totals=counts,left=logs),cpu_s=cores.cpu()-a,
           wall_s=time.monotonic()-w,peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(phys,counts,z['cpu_s']); ref=here/f'o{t}-{k}.json.gz'
    if forest:z['checked']['forest']=forest
    if '--record'in sys.argv:ref.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0))
    else:assert z['checked']==json.load(gzip.open(ref))['checked']
if __name__=='__main__':
    d=Path(sys.argv[1])
    if sys.argv[2]=='prep':build(d)
    else:run(d,Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),
        sys.argv[sys.argv.index('--gpu')+1:][:2]if '--gpu'in sys.argv else None)

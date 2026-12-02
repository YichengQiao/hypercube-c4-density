"""Enumerate every >=54-edge five-cube through a least-used direction and price its ten facets."""
from pathlib import Path
import sys, subprocess, tempfile, resource, time, hashlib, json, argparse
from io import BytesIO
from collections import Counter
from functools import cache
from geometry import edges
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
subsys=J/'phase19/catalogue'
sys.path.insert(0,str(subsys))
import five
D=J.parent/'sources/upper683'
def physical_faces():
    es=[(x,i) for i in range(4) for x in range(16) if not x>>i&1]
    assert len(es)==32
    index={t:i for i,t in enumerate(es)};out=[]
    for k in range(5):
        axes=[i for i in range(5) if i!=k]
        for b in [0,1]:
            row=[]
            for x,i in edges(4):
                y=(b<<k)|sum(((x>>j)&1)<<d for j,d in enumerate(axes))
                i=axes[i]
                row.append(64+(y&15) if i==4 else 32*(y>>4)+index[y&15,i])
            out.append(row)
    assert all(len(set(l))==32 for l in out)
    return out
def run():
    lo=54
    roots,labels=five.inputs()
    base=(subsys/'five.cpp').read_text()
    base=base.replace('int lo=55-a.m-b.m','int lo=54-a.m-b.m')
    assert 'int lo=54-a.m-b.m' in base
    # Classifying anchored configurations suffices for an isometry-invariant maximum.
    driver="""#define main upstream_oracle_main
#include "independent_q4.cpp"
#undef main
#include <unordered_map>
int main(int argc,char**argv){
 initialize_edges();auto in=readinput(argv[1],argv[2]);auto t=make_scores(in);auto geom=make_geometry();
 int F[10][32];for(auto &row:F)for(auto &x:row)std::cin>>x;
 std::unordered_map<U,L> memo;
 auto val=[&](U m){auto it=memo.find(m);if(it!=memo.end())return it->second;
   L z=narrow(literal_score(m,in,t,geom));memo[m]=z;return z;};
 L best[3]={-(1LL<<60),-(1LL<<60),-(1LL<<60)};U a,b,s;
 std::array<U,3> witnesses[3]; int count[3]={};
 while(std::cin>>a>>b>>s){U es[3]={a,b,s}; int n=__builtin_popcount(a)+__builtin_popcount(b)+__builtin_popcount(s);
   need(n>=54&&n<=56,"five size");L total=0;
   for(auto &row:F){U m=0; for(int i=0;i<32;++i)m|=((es[row[i]/32]>>(row[i]%32))&1U)<<i;total+=val(m);}
   ++count[n-54];if(total>best[n-54]){best[n-54]=total;witnesses[n-54]={a,b,s};}
 }
 for(int i=0;i<3;++i){std::cout<<i+54<<" "<<count[i]<<" "<<best[i];for(U x:witnesses[i])std::cout<<" "<<x;std::cout<<'\\n';}
}
"""
    # Requests actual words; original two-bin histogram is replaced by observed totals below.
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);(d/'five.cpp').write_text(base);(d/'price.cpp').write_text(driver)
        for name in ('five','price'):
            subprocess.run(['g++','-std=c++20','-O3','-mpopcnt','-I',D,d/(name+'.cpp'),'-o',d/name],check=True)
        meta=' '.join(map(str,[len(roots),len(labels),*roots,*labels]))
        gp=subprocess.run([d/'five','words'],input=meta.encode(),capture_output=True,check=True)
        data=' '.join(str(n) for row in physical_faces() for n in row).encode()+b'\n'+gp.stdout
        proc=subprocess.check_output([d/'price',D/'oracle_matrices.txt',D/'oracle_linear.txt'],input=data)
    ans=[list(map(int,row.split())) for row in proc.splitlines() if row.split()[0] in (b'54',b'55',b'56')]
    assert ans[1][1]==1817 and ans[2][1]==42
    return dict(inputs=[len(roots),len(labels)],anchored=ans,boards=int(gp.stderr.split()[0]))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');cfg=ap.parse_args()
    st=time.monotonic();t=run();t0=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=[time.process_time()+t0.ru_utime+t0.ru_stime,time.monotonic()-st,t0.ru_maxrss];print(t,cost)
    p=HERE/'five.json'
    if cfg.record:p.write_text(json.dumps(dict(checked=t,cost=cost),indent=1)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==t

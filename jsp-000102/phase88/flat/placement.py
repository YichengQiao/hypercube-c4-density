"""Compare actual pre-quotient words against phase81 two-anchor enumeration."""
from replay import *
HEAD=r'''
#include "../../phase80/broad/geometry.hpp"
#include <cstdint>
int pc(int u){return popcount(unsigned(u));}
int weight;long N=0,G=0;
set<string>signatures;
const uint16_t *rmap=nullptr,*tmap=nullptr;
void inspect(int (&w)[15]){
 int flip[16384]={},degree[256]={},inc[8]={};
 for(int e:w){
   degree[e/8]++;degree[endv(e)]++;
   for(int f:squares[e]){
      int z=1-2*flip[f];flip[f]^=1;
      inc[f/2048]+=z;inc[f/256%8]+=z;
   }
 }
 assert(accumulate(inc,inc+8,0)==114&&inc[7]==7);
 if(*min_element(inc,inc+8)<7)return;
 for(int e:w){
    int missing=0;for(int f:squares[e])missing+=!flip[f];
    if(!missing)return;
 }
 for(int x=0;x<256;x++){
   if(degree[x]>4)return;
   if(degree[x]==4)for(int i=0;i<8;i++)
     if(degree[x^(1<<i)]==4&&find(w,w+15,edge(x,i))==w+15)return;
 }
 int mv[1024];
 if(rmap)for(int e:all_edges)if(endv(e)<128)mv[tmap[rmap[e]]]=e;
 array<int,15> q;
 for(int i=0;i<15;i++)q[i]=rmap?mv[w[i]&1023]+(w[i]&1024):w[i];
 sort(q.begin(),q.end());
 for(int e:q)cout<<e<<" ";
 cout<<"\n";
}
'''
def compile(t):
    z=(J/'phase81/five/last.cpp').read_text()
    z=z[z.index('#include <fstream>'):]
    z=z[:z.index('     ++num;')]+'''int arr[15];
     for(int i=0;i<15;i++)arr[i]=w[i]^(x==8?1024:0);
     inspect(arr);'''+z[z.index('  };',z.index('     ++num;')):]
    sv=(P/'anchor.cpp').read_text().replace('if(overlap==4)inspect(w);',
        'if(overlap==4){rmap=r.data();tmap=t.data();inspect(w);}')
    for name,src in [('old',z),('s6',(P/'extra.cpp').read_text()),('s7',sv)]:
        sp.run(['g++','-std=c++20','-O3','-march=native','-I',str(P),'-x','c++','-','-o',str(t/name)],
            input=(HEAD+src).encode(),check=True)
    sp.run(['g++','-std=c++20','-O3','-march=native',J/'phase81/axis/upper.cpp','-o',t/'u'],check=True)
def sample(t,m,a,n):
    def side(x,d):return sp.check_output([t/'u',str(x),str(3*x-d//2)],stderr=sp.DEVNULL)
    q=side(m,a);r=side(15-m,50-a);left=m
    if m==7 and len(q)>len(r):q,r,left=r,q,15-m
    lines=r.splitlines(True);r=b''.join(lines[::max(1,len(lines)//n)][:n])
    f=t/'low';f.write_bytes(q)
    cmds=[[t/'old','0',str(left),f,'7'],[t/('s'+str(m)),str(m),str(a),str(left),f]]
    x,y=[sorted(sp.check_output(c,input=r,stderr=sp.DEVNULL).splitlines(True))for c in cmds]
    assert len(x)>0 and x==y and len(set(x))==len(x)
    print(m,a,n,len(x),flush=True)
    return [m,a,n,sha(q),sha(r),len(x),sha(b''.join(x))]
if __name__=='__main__':
    if not __debug__:raise ValueError()
    tic=cpu()
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);compile(t)
        rows=[sample(t,*args)for args in [(6,20,29),(7,22,17),(7,28,41)]]
    loc=P/'placement.json'
    result=dict(checked=rows,cpu_s=cpu()-tic)
    if '--record'in sys.argv:loc.write_text(json.dumps(result,indent=2)+'\n')
    else:assert json.loads(loc.read_bytes())['checked']==rows
    print('CPU',result['cpu_s'])

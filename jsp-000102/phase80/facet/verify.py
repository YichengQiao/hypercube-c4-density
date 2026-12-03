"""Generate all six chamber types from the 32 slots of a Q4, even k=4."""
from generate import *
def verify(d):
 t=cpu();w=time.monotonic()
 p=(D/'single.cpp').read_text().split('int main(int ac')[0].replace('int want=popcount(h)==3?41:39;', 'int want=36+2*popcount(h)-gap;').replace('void lessChart','int gap;\nvoid lessChart')
 p+=r'''
int main(int ac,char**av){
 setup();ifstream f(av[1],ios::binary);
 for(gap=0;gap<=1;gap++){
   seen.clear();small.clear();
   for(U h=1;h<65536;h++)if(popcount(h)>=2&&popcount(h)<=4)lessChart(h);
   if(!gap){
     set<int> ids;
     for(G g:small)ids.insert(root[idx.at(g)]);
     assert(ids.size()==small.size()&&ids.size()==where.size());
   }else{
      std::set<G>canon;
      auto least=[](G x){G v=x;for(auto&m:ops)v=min(v,m.apply(x));return v;};
      G x;
      while(f.read((char*)x.data(),10))assert(canon.insert(least(x)).second);
      assert(canon.size()==small.size());
      for(G g:small)assert(canon.erase(least(g)));
      assert(canon.empty());
   }
   for(int k:{2,3,4}){
      long count=0,mass=0;
      for(G g:small)if(popcount(g[4])==16-k){
          int n=0;for(auto&m:ops)n+=m.apply(g)==g;
          count++;mass+=768/n;
      }
      cout<<gap<<" "<<k<<" "<<count<<" "<<mass<<endl;
   }
 }
}
'''
 b=d/'verify';subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(D),'-x','c++','-','-o',b],input=p.encode(),check=True)
 with (d/'data').open('rb')as f:
    z=subprocess.run([b,d/'single'],stdin=f,check=True,capture_output=True,timeout=30)
 a=[list(map(int,s.split()))for s in z.stdout.splitlines()]
 print(a)
 save('verify',a,t,w)
if __name__=='__main__':verify(Path(sys.argv[1]))


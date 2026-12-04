#include "complete.hpp"
using U=uint32_t;
int main(int argc,char**argv){
 Frame a(atoi(argv[1]),atoi(argv[2]));int L=atoi(argv[3]);U w;
 vector<int> bs[28];
 for(int e:a.pool)for(int i=0;i<28;i++)if((a.reached[e]>>i)&1)bs[i].push_back(e);
 long long count[7]{};
 Complete c(a.left,a.right,L);
 while(cin>>w){c.prepare(w);
    array<int,7> m{}; 
    auto visit=[&](auto&& self,int n,U have,U once){
       for(int i=1;i<=n;++i)if(!(a.reached[m[i]]&once&w))return;
       if((have&w)==w){
          count[n]++;c.run(m,n);
          if(argc>4){cout<<w;for(int i=1;i<=n;i++)cout<<' '<<m[i];cout<<'\n';}return;
       }
       if(n==6)return; 
       auto want=w & ~have;
       for(int e:bs[countr_zero(want)]){
          U bits=a.reached[e];U hit=bits|have;
          if(popcount(hit&~w&~a.reached[0])>L)continue;
          m[n+1]=e;
          self(self,n+1,hit,(once&~bits)|(bits&~have));
       }
    };
    visit(visit,0,0,0);
 }
 for(auto x:count)cerr<<x<<" ";cerr<<"\n";for(auto x:c.partial)cerr<<x<<" ";cerr<<c.ends<<" "<<c.pass<<endl;
}

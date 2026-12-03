#include "../../phase72/repeat/engine.hpp"
using Sig=array<pair<int,int>,6>;
G read(){G w;for(auto&v:w)cin>>v;return w;}
int main(){
  map<V,vector<G>>cat[2];int n;
  for(auto&row:cat){
    cin>>n;while(n--){G s=read();row[ordered(spectrum(s))].push_back(s);}
  }
  cin>>n;while(n--){
    Sig t;V a,b;int i=0;
    for(auto&[x,y]:t){cin>>x>>y;a[i]=x;b[i]=y;i++;}
    a=ordered(a);b=ordered(b);long count=0;
    auto solve=[&](){
        for(auto g0:cat[0][a])for(auto g1:cat[1][b]){
          V p{0,1,2,3,4,5};
          do{
            Sig sig;for(int i=0;i<6;i++)sig[i]={popcount(g0[p[i]]),popcount(g1[i])};
            sort(sig.begin(),sig.end());
            if(sig!=t)continue;
            for(int z=0;z<64;z++){
              count++;G u=base.push(g0),v=Move(p,z).push(g1);
              if(matching(u,v,27)>27)continue;
              cout<<count<<" "<<matching(u,v,32);
              for(G f:{u,v})for(auto k:f)cout<<" "<<k;
              cout<<endl;return;
            }
          }while(next_permutation(p.begin(),p.end()));
        }
        cout<<count<<" -1"<<endl;
    };solve();
  }
}

#include "../../phase72/bulk/common.hpp"
int main(int argc,char**argv){
 Data db(argv[1]);int n;cin>>n;set<V> ok;
 for(int i=0;i<n;i++){V v;for(auto &u:v)cin>>u;ok.insert(v);}
 int ix,ch;
 while(cin>>ix>>ch){
   G q;for(auto&v:q)cin>>v;
   auto g=base.push(q);
   assert(popcount(q[5])==27);
   long all=0,fit=0,better=0;
   for(auto [v,idx]:db.spec){
     if(v[5]!=24)continue;
     V u=spectrum(q);
     for(int i=0;i<5;i++)u[i]+=v[i];
     u[5]=37;u=ordered(u);
     if(!ok.count(u))continue;
     all+=idx.second-idx.first;
     if(!ch)continue;
     for(int j=idx.first;j<idx.second;j++){
         int m=matching(g,db.b[j],27);fit+=(m<=27);better+=m<27;
     }
   }
   cout<<ix<<" "<<all<<" "<<(ch?fit:-1)<<" "<<(ch?better:-1)<<endl;
 }
}

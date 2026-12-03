#include "../../phase72/repeat/engine.hpp"
using R=array<int,5>;using B=map<U,map<R,vector<G>>>;
G read(){G s;for(auto&i:s)cin>>i;return s;}
void put(B&v,G g){
 auto occ=[&](int x,int d)->bool{if(!(popcount(U(x))&1))x^=1<<d;return g[d]>>(x&31)&1;};
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int x=0;x<64;x++)if(!(x&((1<<i)|(1<<j)))){
  assert(!(occ(x,i)&&occ(x,j)&&occ(x^(1<<i),j)&&occ(x^(1<<j),i)));}
 R s;for(int i=0;i<5;i++)s[i]=popcount(g[i]);v[~g[5]][s].push_back(g);
}
int main(){
 B low,high;int n;cin>>n;set<G>once;
 for(int i=0;i<n;i++){auto g=base.push(read());assert(once.insert(g).second);put(low,g);}
 cin>>n;std::set<G>full;
 for(int i=0;i<n;i++){
  G a=read();V p{0,1,2,3,4,5};
  do{
    int k=find(p.begin(),p.end(),5)-p.begin();if(popcount(a[k])!=25)continue;
    for(int t=0;t<64;t++)full.insert(Move(p,t).push(a));
  }while(next_permutation(p.begin(),p.end()));
 }
 assert(full.size()==30720);
 for(auto r:full)put(high,r);
 cin>>n;while(n--){
   U h,k;R q;cin>>h>>k;for(auto&v:q)cin>>v;
   long tests=0,fit=0;
   for(auto&[v,gs]:low[h]){
      R w;for(int j=0;j<5;j++)w[j]=q[j]-v[j];
      auto &f=high[k][w];tests+=gs.size()*f.size();
      for(auto a:gs)for(auto b:f)if(matching(a,b,28)<=28)fit++;
   }
   cout<<tests<<" "<<fit<<"\n";
 }
}

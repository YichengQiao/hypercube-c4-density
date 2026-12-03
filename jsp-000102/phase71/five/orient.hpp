#include "sparse.hpp"
using Near=pair<M,S>;
map<Near,vector<M>> byD;
map<M,vector<pair<M,int>>> refs;
map<Near,set<M>> query;
void loadNear(const char* path){
 ifstream f(path);assert(f);Q h;int n,j;
 while(f>>n>>h){
    S s;for(auto& a:s)f>>a;f>>j;
    if(cut::table(M(h))[31]>=101)byD[{M(h),s}].push_back(h>>32);
 }
 set<M> done;
 for(auto& [p,b]:byD)if(done.insert(p.first).second)
   for(int i=0;i<(int)maps.size();i++)refs[maps[i](p.first)].emplace_back(p.first,i);
}
set<M> &possible(M m,S sp){
 auto [it,ok]=query.emplace(Near{m,sp},set<M>{});
 if(ok)for(auto [m0,i]:refs[m]){
   auto &t=maps[i];S e;
   for(int j=0;j<5;j++)e[j]=sp[t.p[j]];
   for(M h:byD[{m0,e}])it->second.insert(t(h));
 }
 return it->second;
}
map<G,vector<Block>> atlas;
const auto &full(G g){
 if(!atlas.count(g)){auto &x=atlas[g];for(auto &r:extend(g))if(get<0>(r)==132)x.push_back(r);}
 return atlas[g];
}
array<long,8> ext{};
void paint(H6 c,M m,S s,H6 F){
 int ix=-1;
 for(auto &[a,b,cl,cr,h,H,u,v]:far){
  ix++;
  if(85-N(u)-N(v)!=40||six(cl,cr,~h)!=c)continue;
  S y=spec(a)+spec(b)+spec(cl)+spec(cr),w;
  for(int i=0;i<5;i++){y[i]=85-y[i];w[i]=y[i]-s[i];}
  for(M H:possible(m,y)){
    ext[0]++;
    auto &price=cut::table(H);
    bool ok=true;SS z;int quota[32]={};
    for(int t=1;t<32;t++){
      int j=__builtin_ctz(t);
      if((quota[t]=quota[t^(1<<j)]+w[j])>price[t]){ok=false;break;}
    }
    if(!ok)continue;
    ext[1]++;
    auto hit=[&](int i){return H|(H>>(1<<i));};
    for(int sh=0;sh<2;sh++)for(auto [t,g,l]:full(sh?b:a)){
      ext[2]++;
      bool ok=true;
      for(int i=0;i<5;i++)if(N(slot[i][g[i]]&hit(i))<w[i]-16)ok=false;
      if(!ok)continue;
      ext[3]++;
      M ab[5],dg[5],can[5];S need;
      for(int i=0;i<5;i++){
        ab[i]=slot[i][(sh?a:b)[i]];
        can[i]=slot[i][65535]&~(slot[i][g[i]]&~hit(i));need[i]=w[i]-N(g[i]);
        dg[i]=need[i]==N(can[i])?can[i]:0;
      }
      H6 share={},strong=six(sh?G{}:g,sh?g:G{},~H);
      for(int i=0;i<5;i++){share[i]=ab[i]&dg[i];strong[i]|=Q(dg[i])<<(32*(1-sh));}
      int lim=32-130+n(sh?a:b)+105-n(g);
      if(greedy(share)>lim||greedy(multi(strong,F))>24)continue;
      if(augment(share)>lim||augment(multi(strong,F))>24)continue;
      ext[4]++;
      Branch test{strong,F,32*(1-sh),lim,ab,can,need};
      bool live=test.go();ext[7]+=test.nodes;
      if(!live)continue;
      ext[5]++;ext[6]+=test.nodes>128;
      cout<<ix<<" "<<m<<" "<<H<<" "<<sh<<" "<<l;
      for(auto t:s)cout<<" "<<t;
      for(auto t:g)cout<<" "<<t;
      cout<<endl;
    }
  }
 }
}

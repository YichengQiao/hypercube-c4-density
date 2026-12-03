// Complete lower bound on the two independent Q6 restrictions of the light crossing graph.
#include "../../phase67/construction/matching.hpp"
#include <map>
#include <set>
#include <fstream>
using Tiny=array<int,6>;
using Small=array<unsigned char,64>;
struct Best {int n=33; Bank first{};};
struct State {
 int id,trim; Bank near[2];Tiny total{};
 map<Tiny,array<Best,2>> table;
 set<pair<Tiny,Tiny>> pairs;
};
Bank packed(const Small& s){
 Bank v{};for(int x=0;x<64;x++)if(popcount((unsigned)x)%2==0)for(int i=0;i<6;i++)if(s[x]>>i&1)v[i]|=1ULL<<x;return v;
}
Tiny count6(const Bank& b){Tiny v;for(int i=0;i<6;i++)v[i]=popcount(b[i]);return v;}
Bank shift(Bank b,int tr){
 for(int j=0;j<6;j++)if(tr>>j&1)for(int i=0;i<6;i++)b[i]=movebit(b[i],j);
 if(popcount(unsigned(tr))%2)for(int i=0;i<6;i++)b[i]=movebit(b[i],i);
 return b;
}
#ifndef FAR_HELPERS_ONLY
int main(int argc,char**argv){
 assert(argc==4);ifstream a(argv[1]),b(argv[2]);ofstream out(argv[3]);vector<Small> atlas;vector<State> states;int id,trim;
 while(a>>id){
  Small q;for(auto& x:q){int z;a>>z;x=z;}atlas.push_back(q);
 }
 while(b>>id>>trim){
  State st{};st.id=id;st.trim=trim;
  for(int t=0;t<2;t++){Small s;for(auto&x:s){int z;b>>z;x=z;}st.near[t]=packed(s);}
  for(int i=0;i<6;i++)st.total[i]=popcount(st.near[0][i])+popcount(st.near[1][i]);
  states.push_back(st);
 }
 set<Tiny> profiles;
 for(auto& g:atlas){
  auto v=count6(packed(g));sort(v.begin(),v.end());
  do{profiles.insert(v);}while(next_permutation(v.begin(),v.end()));
 }
 for(auto& s:states)for(auto u:profiles)for(auto v:profiles){
  int removed=0;bool possible=true;
  for(int i=0;i<6;i++){int z=u[i]+v[i]+s.total[i]-85;if(z<0)possible=false;removed+=z;}
  if(possible&&removed==s.trim){s.table[u];s.table[v];s.pairs.emplace(u,v);}
 }
 unsigned long long alignments=0,checks=0;
 for(auto& raw:atlas){
  Tiny perm{0,1,2,3,4,5};
  do{
   array<int,64> m{};for(int x=1;x<64;x++)m[x]=m[x&(x-1)]|(1<<perm[countr_zero(unsigned(x))]);
   Small g;for(int x=0;x<64;x++)g[m[x]]=m[raw[x]];
   Bank base=packed(g);const auto profile=count6(base);
   vector<pair<const Bank*,Best*>> active;
   for(auto&s:states){auto pos=s.table.find(profile);if(pos!=s.table.end())
     for(int k=0;k<2;k++)active.emplace_back(&s.near[k],&pos->second[k]);}
   for(int t=0;t<64;t++){
     auto f=shift(base,t);alignments++;checks+=active.size();
     for(auto [n,target]:active){int m=matching(*n,f,target->n);if(m<target->n){target->n=m;target->first=f;}}
   }
  }while(next_permutation(perm.begin(),perm.end()));
 }
 cerr<<"placements "<<alignments<<" single-chamber calls "<<checks<<" active states "<<states.size()<<"\n";
 for(auto& s:states){
  int floor=1000;
  for(const auto& [u,v]:s.pairs)floor=min(floor,s.table[u][0].n+s.table[v][1].n);
  out<<"N "<<s.id<<" "<<s.trim<<" "<<floor<<" "<<s.table.size()<<" "<<s.pairs.size()<<"\n";
  for(const auto& [v,tab]:s.table){
    out<<"T "<<s.id;for(auto d:v)out<<" "<<d;
    for(const Best& f:tab){out<<" "<<f.n;for(int j=0;j<6;j++)out<<" "<<f.first[j];}out<<"\n";
  }
 }
}
#endif

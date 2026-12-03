// Independent terminal: enumerate *all* 28-site covers of the far intersection,
// then maximize the total number of permitted outer crossings by bipartite matching.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
using namespace std;
using U=uint64_t;using Layer=array<U,6>;using A=array<U,64>;
struct Price {
 U H=0;long long nodes=0,leaves=0,limit;bool capped=false;
 Layer a,b,f,g;
 A inter{},base{};int best=65;U example=0;
 bool edge(const Layer& graph,int x,int d){int e=popcount((unsigned)x)&1?x^(1<<d):x;return graph[d]>>e&1;}
 void geometry(){
  for(int x=0;x<64;x++)for(int d=0;d<6;d++){
   if(edge(f,x,d)&&edge(g,x,d))inter[x]|=1ULL<<(x^(1<<d));
   bool upper=popcount((unsigned)x)&1;
   if(upper?edge(b,x,d)&&edge(g,x,d):edge(a,x,d)&&edge(f,x,d))base[x]|=1ULL<<(x^(1<<d));
  }
 }
 int matching(const A& edges,int stop){
  int mate[64];fill(mate,mate+64,-1);U left=0,free=~U(0);int n=0;
  for(int x=0;x<64;x++){
    U next=edges[x]&free;
    if(next){int y=countr_zero(next);free^=1ULL<<y;mate[y]=x;if(++n>=stop)return n;}
    else if(edges[x])left|=1ULL<<x;
  }
  auto augment=[&](auto&& self,int x,U& visited)->bool{
    U ns=edges[x]&~visited;
    while(ns){
      int y=countr_zero(ns);U mask=1ULL<<y;visited|=mask;
      if(mate[y]<0||self(self,mate[y],visited)){mate[y]=x;return true;}
      ns&=~visited;
    }return false;
  };
  while(left){int x=countr_zero(left);left&=left-1;U visited=0;
    if(augment(augment,x,visited)&&++n>=stop)return n;
  }return n;
 }
 void leaf(U cover){
   if(leaves>=limit){capped=true;return;}
   leaves++;assert(popcount(cover)==28);U far=~cover,cross=far&~H;
   A graph=base;
   for(U z=cross;z;z&=z-1){int x=countr_zero(z);graph[x]|=1ULL<<x;}
   int n=matching(graph,best);
   if(n<best){best=n;example=far;}
 }
 void choose(U cover,U options,int need){
   if(capped)return;
   if(need==0){leaf(cover);return;}
   while(popcount(options)>=need && !capped){U x=options&-options;options^=x;choose(cover|x,options,need-1);}
 }
 void solve(U cover,U inside){
   if(capped)return;
   nodes++;int remaining=28-popcount(cover);
   U unknown=~(cover|inside);if(remaining<0||remaining>popcount(unknown))return;
   int mx=0,w=-1;A local{};
   for(U z=unknown;z;z&=z-1){
     int x=countr_zero(z);U nb=inter[x]&unknown;int n=popcount(nb);
     if(n>mx){mx=n;w=x;}
     if(popcount((unsigned)x)%2==0)local[x]=nb;
   }
   if(!mx){choose(cover,unknown,remaining);return;}
   if(matching(local,remaining+1)>remaining)return;
   solve(cover|(1ULL<<w),inside);
   solve(cover|(inter[w]&unknown),inside|(1ULL<<w));
 }
};
int main(int argc,char**argv){
 assert(argc==4);ifstream input(argv[1]);ofstream output(argv[2]);int id;U H;int cnt=0;
 while(input>>id>>H){
   Price p;p.H=H;p.limit=atoll(argv[3]);
   for(auto* bank:{&p.a,&p.b,&p.f,&p.g})for(auto& u:*bank)input>>u;
   p.geometry();p.solve(0,0);output<<id<<" "<<p.nodes<<" "<<p.leaves<<" "<<p.capped<<" "<<p.best<<" "<<p.example<<"\n";cnt++;
 }
}

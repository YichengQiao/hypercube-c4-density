// Enumerate additions to both Q7 facets. Deletions are chosen only to hit a
// square completed by the next addition. Cross-edges are optimized by matching.
#define main inherited_matching_main
#include "../../phase19/layers_audit/self.cpp"
#undef main
#include <chrono>
#include <cstdlib>
#include <string>
using std::vector;
struct Triple {int edge[3];};
struct LayerSearch {
 int K; long long limit; bool capped=false;
 std::array<bool,2048> old{},on{};
 std::array<std::array<Triple,6>,2048> blocks{};
 std::array<Bank,2> bank{};
 vector<int> available,added,deleted;
 long long nodes[16]{},eligible[16]{},visits=0,branches=0;
 int best[16],minDelete[16]; vector<int> bestA[16],bestD[16];
 static int code(int x,int i){return 8*(x&~(1<<i))+i;}
 void toggle(int e){
  on[e]=!on[e];int x=e/8,d=e%8,side=x>>7;x&=127;if(std::popcount((unsigned)x)%2)x^=1<<d;
  bank[side][d]^=U(1)<<(x&63);
 }
 LayerSearch(int bound,long long cap):K(bound),limit(cap){
  std::fill_n(best,16,-1);std::fill_n(minDelete,16,99);
  int x,y;while(std::cin>>x>>y)if((x>>7)==(y>>7)){
   int d=std::countr_zero((unsigned)(x^y));int e=code(x,d);old[e]=true;toggle(e);
  }
  for(x=0;x<256;x++)for(int d=0;d<7;d++)if(!(x>>d&1)){
   int e=code(x,d),n=0;if(!old[e])available.push_back(e);
   for(int j=0;j<7;j++)if(j!=d)blocks[e][n++]={{code(x^(1<<j),d),code(x,j),code(x^(1<<d),j)}};
  }
 }
 void put(int e,int next,const std::array<Triple,6>&options,const int size[],int n,int idx){
  if(capped)return;
  if(idx<n){
   for(int a=0;a<size[idx];a++){int v=options[idx].edge[a];toggle(v);deleted.push_back(v);
    put(e,next,options,size,n,idx+1);deleted.pop_back();toggle(v);}
   return;
  }
  toggle(e);added.push_back(e);search(next);added.pop_back();toggle(e);
 }
 void search(int start){
  if(++visits>limit){capped=true;return;}
  int t=added.size(),r=deleted.size();
  nodes[t]++;minDelete[t]=std::min(minDelete[t],r);
  if(r<=t){
   eligible[t]++;Matcher m;int matching=m.value(bank[0],bank[1],65);
   int edgeTotal=1024-128-int(available.size())+t-r+128-matching;
   if(edgeTotal>best[t]){best[t]=edgeTotal;bestA[t]=added;bestD[t]=deleted;}
  }
  if(t==K)return;
  for(int i=start;i<(int)available.size()&&!capped;i++){
   int e=available[i],n=0;bool no=false;std::array<Triple,6> opt;int sz[6];
   for(auto &f:blocks[e]){
    const int a=f.edge[0],b=f.edge[1],c=f.edge[2];
    if(!(on[a]&&on[b]&&on[c]))continue;
    if(r+n==K){no=true;break;}
    sz[n]=0;for(int v:f.edge)if(old[v])opt[n].edge[sz[n]++]=v;
    if(!sz[n]){no=true;break;}n++;
   }
   if(!no){branches++;put(e,i+1,opt,sz,n,0);}
  }
 }
 void emit(){
  std::cout<<(capped?"CAPPED":"COMPLETE")<<" "<<visits<<" "<<branches<<"\n";
  for(int t=0;t<=K;t++){std::cout<<t<<" "<<nodes[t]<<" "<<minDelete[t]<<" "<<eligible[t]<<" "<<best[t];
   for(int z:bestA[t])std::cout<<" "<<z;std::cout<<" :";
   for(int z:bestD[t])std::cout<<" "<<z;std::cout<<"\n";}
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 LayerSearch s(std::stoi(argv[1]),std::stoll(argv[2]));if(s.K>14||s.K<0)return 2;
 s.search(0);s.emit();
}

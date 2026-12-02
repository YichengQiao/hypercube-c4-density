// Single-facet enumeration. Static blocker counts only prune impossible additions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using U=uint64_t;
using Face=std::array<int,4>;
struct Local {
 int k,side;long long limit,nodes=0,pruned=0;bool capped=false;
 std::array<bool,1024> old{},on{};
 std::array<std::vector<int>,1024> faces,owns;
 std::vector<Face> squares;
 std::vector<int> missing,faceOwner,currentA,currentD;
 std::array<int,1024> id{},cost{};
 std::vector<int> killed;
 // At most 149 missing edges; keep a spare machine word.
 U bucket[7][3]{};long long totals[17]{};
 std::set<std::pair<std::vector<int>,std::vector<int>>> results;
 int edge(int x,int d){return (x&~(1<<d))*8+d;}
 Local(int K,int S,long long L):k(K),side(S),limit(L){
  int x,y;while(std::cin>>x>>y){if(x>>7!=side || y>>7!=side)continue;
   int e=edge(x&127,std::countr_zero((unsigned)(x^y)));old[e]=on[e]=true;}
  for(x=0;x<128;x++)for(int d=0;d<7;d++)if(!(x>>d&1)&&!old[edge(x,d)]){
   id[edge(x,d)]=missing.size();missing.push_back(edge(x,d));}
  if(missing.size()>192)std::exit(2);
  for(x=0;x<128;x++)for(int i=0;i<7;i++)for(int j=0;j<i;j++)if(!(x&(1<<i|1<<j))){
   Face f{edge(x,i),edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j)};
   int q=squares.size(),absent=0,last=-1;
   for(int e:f){faces[e].push_back(q);if(!old[e]){absent++;last=id[e];}}
   if(!absent)std::exit(3);
   squares.push_back(f);faceOwner.push_back(absent==1?last:-1);killed.push_back(0);
   if(absent==1){cost[last]++;for(int e:f)if(old[e])owns[e].push_back(q);}
  }
  for(int i=0;i<(int)missing.size();i++)bucket[cost[i]][i/64]|=U(1)<<(i%64);
 }
 void removal(int e,int dir){
  on[e]=(dir<0);
  for(int f:owns[e]){int oldK=killed[f];killed[f]+=dir;
   if(oldK&&killed[f])continue;
   int i=faceOwner[f],k0=cost[i];cost[i]-=dir;
   U bit=U(1)<<(i%64);bucket[k0][i/64]^=bit;bucket[cost[i]][i/64]^=bit;
  }
 }
 void choose(int idx,int next,int f[6][3],int widths[6],int at,int n){
  if(capped)return;
  if(at<n){for(int j=0;j<widths[at];j++){int e=f[at][j];removal(e,1);currentD.push_back(e);
   choose(idx,next,f,widths,at+1,n);currentD.pop_back();removal(e,-1);}return;}
  on[missing[idx]]=true;currentA.push_back(missing[idx]);walk(next);currentA.pop_back();on[missing[idx]]=false;
 }
 void walk(int start){
  if(++nodes>limit){capped=true;return;}
  int a=currentA.size(),d=currentD.size();totals[a]++;
  if(d<=a){auto dels=currentD;std::sort(dels.begin(),dels.end());results.insert({currentA,dels});}
  if(a==k)return;
  U allowed[3]{};int count=0;
  for(int w=start/64;w<3;w++){
   for(int st=0;st<=std::min(k-d,6);st++)allowed[w]|=bucket[st][w];
   if(w==start/64)allowed[w]&=~U(0)<<(start%64);
   count+=std::popcount(allowed[w]);
  }
  if(count<std::max(1,d-a)){pruned++;return;}
  for(int w=start/64;w<3&&!capped;w++)for(U b=allowed[w];b&&!capped;b&=b-1){
   int idx=w*64+std::countr_zero(b),e=missing[idx];
   int opt[6][3],widths[6],n=0;bool ok=true;
   for(int q:faces[e]){
    int h=0;std::array<int,3> cand{};bool blocked=true;
    for(int v:squares[q])if(v!=e){if(!on[v]){blocked=false;break;}if(old[v])cand[h++]=v;}
    if(!blocked)continue;
    if(!h||d+n==k){ok=false;break;}
    widths[n]=h;std::copy_n(cand.data(),h,opt[n]);n++;
   }
   if(ok)choose(idx,idx+1,opt,widths,0,n);
  }
 }
 void emit(){
  std::cout<<(capped?"CAPPED":"COMPLETE")<<' '<<k<<' '<<side<<' '<<nodes<<' '<<pruned<<' '<<results.size()<<'\n';
  for(auto &[a,d]:results){std::cout<<a.size()<<' '<<d.size();
   for(int e:a)std::cout<<' '<<e;for(int e:d)std::cout<<' '<<e;std::cout<<'\n';}
 }
};
int main(int argc,char**argv){if(argc!=4)return 1;int k=std::stoi(argv[1]);if(k<0||k>16)return 1;
 Local s(k,std::stoi(argv[2]),std::stoll(argv[3]));s.walk(0);s.emit();}

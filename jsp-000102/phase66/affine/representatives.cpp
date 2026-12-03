#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cinttypes>
#include <cstdio>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;using W=uint64_t;
using Action=array<array<W,256>,8>;
int main(int argc,char**argv){
 assert(argc==3);int root=atoi(argv[1]);FILE*src=fopen(argv[2],"r");assert(src);
 int n;assert(scanf("%d",&n)==1&&n>0);
 vector<Action> maps(n);for(auto&f:maps)for(int g=0;g<8;g++){
  W single[8];for(auto&b:single){int x;assert(scanf("%d",&x)==1&&x>=0&&x<64);b=W(1)<<x;}
  for(unsigned v=1;v<256;v++)f[g][v]=f[g][v&(v-1)]|single[countr_zero(v)];
 }
 int i,g;W h;unordered_map<W,unsigned char> rows;std::vector<W> marked;
 while(fscanf(src,"%d %" SCNx64 " %d",&i,&h,&g)==3){
  if(i<root)continue;if(i>root)break;
  assert(rows.emplace(h,g).second);marked.push_back(h);
 }
 sort(marked.begin(),marked.end());uint64_t total=0;
 for(W v:marked){int fp=0;bool leader=true;
  for(const auto&f:maps){
   W u=0;for(int b=0;b<8;b++)u|=f[b][(v>>(8*b))&255];
   if(u<v){leader=false;break;}assert(rows.at(u)==rows.at(v));fp+=u==v;
  }
  if(leader){assert(n%fp==0);printf("%016" PRIx64 " %d %d\n",v,n/fp,rows.at(v));total+=n/fp;}
 }
 assert(total==rows.size());fclose(src);
}

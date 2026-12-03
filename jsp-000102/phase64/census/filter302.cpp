#include <array>
#include <algorithm>
#include <bit>
#include <cstdio>
#include <cstdint>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using W=uint64_t;
unsigned extract(W a,W m){
#ifdef __BMI2__
return _pext_u64(a,m);
#else
unsigned y=0,b=1;for(;m;m&=m-1,b<<=1)if(a&(m&-m))y|=b;return y;
#endif
}
struct Cell{W face;std::array<int,256> cost;};
struct Line{int target;std::array<Cell,8> cells;};
int main(){
 unsigned n;if(scanf("%u",&n)!=1)return 2;std::vector<W> masks;
 for(unsigned j=0;j<n;j++){unsigned long long w;if(scanf("%llx",&w)!=1)return 2;masks.push_back(w);}
 int i;while(scanf("%d",&i)==1){
  std::array<Line,20> lines;
  for(auto&l:lines){if(scanf("%d",&l.target)!=1)return 2;for(auto&c:l.cells){
    unsigned long long mask;if(scanf("%llx",&mask)!=1)return 2;c.face=mask;
    for(auto&v:c.cost)if(scanf("%d",&v)!=1)return 2;
  }}
  std::array<unsigned,21> hist{};int maxslack=-100;
  for(W mask:masks){
    int delta=100,pos=0;for(auto&l:lines){int sum=0;for(auto&c:l.cells)sum+=c.cost[extract(mask,c.face)];
      delta=std::min(delta,sum-l.target);if(delta<0)break;pos++;}
    hist[pos]++;maxslack=std::max(maxslack,delta);
    if(pos==20)printf("%d %016llx %d\n",i,(unsigned long long)mask,delta);
  }
  fprintf(stderr,"%d %u %d\n",i,hist.back(),maxslack);
 }
}

/* Screen the unknown 14-hole opposite half under the only possible nonzero period. */
#include <array>
#include <bit>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using W=uint64_t;
unsigned compress(W w,W cell){
#ifdef __BMI2__
    return _pext_u64(w,cell);
#else
    unsigned out=0,b=1;for(;cell;cell&=cell-1,b<<=1)if(w&(cell&-cell))out|=b;return out;
#endif
}
struct Partition{int axes,d,need;std::vector<W> cells;};
int main(){
 std::array<std::vector<int>,5> cap;for(int d=1;d<=4;d++){cap[d].resize(1u<<(1u<<d));for(int&v:cap[d])if(scanf("%d",&v)!=1)return 2;}
 std::vector<Partition> tests;
 for(int d:{4,3,2,1})for(unsigned a=1;a<64;a++)if(std::popcount(a)==d){
    Partition r{int(a),d,43*std::popcount(a&7u)+39*std::popcount(a&56u),{}};
    for(unsigned x=0;x<64;x++)if(!(x&a)){W c=0;for(unsigned y=0;y<64;y++)if((y&~a)==x)c|=W(1)<<y;r.cells.push_back(c);}
    tests.push_back(r);
 }
 std::vector<W> remaining;std::vector<unsigned> hist(tests.size()+1);
 auto visit=[&](auto&&self,int x,int n,W mask)->void{
    if(n==0){
      unsigned i=0;for(;i<tests.size();i++){
        auto& r=tests[i];int b=0;for(W c:r.cells)b+=cap[r.d][compress(mask,c)];
        if(b<r.need)break;
      }
      hist[i]++;if(i==tests.size())remaining.push_back(mask);return;
    }
    for(int j=x;j<=32-n;j++)self(self,j+1,n-1,mask|(W(1)<<j)|(W(1)<<(j^56)));
 };
 visit(visit,0,7,0);
 unsigned sum=0;for(auto h:hist)sum+=h;
 fprintf(stderr,"candidates %u remaining %zu\n",sum,remaining.size());
 for(W m:remaining)printf("%016llx\n",(unsigned long long)m);
}

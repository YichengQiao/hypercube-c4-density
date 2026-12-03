/* Apply partitions of the seven light axes to every surviving far-side candidate. */
#include <algorithm>
#include <array>
#include <bit>
#include <vector>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using W=uint64_t;
unsigned gather(W x,W mask){
#ifdef __BMI2__
return _pext_u64(x,mask);
#else
unsigned out=0,b=1;for(;mask;mask&=mask-1,b<<=1)if(x&(mask&-mask))out|=b;return out;
#endif
}
struct Test{int d;std::vector<W> faces;};
int main(){
 std::array<std::vector<int>,5> cap;
 for(int d=1;d<=4;d++){cap[d].resize(1u<<(1u<<d));for(int&v:cap[d])if(scanf("%d",&v)!=1)return 2;}
 std::vector<Test> tests;
 for(int d:{4,3,2})for(unsigned a=1;a<64;a++)if(std::popcount(a)==d-1){
    Test r{d,{}};
    for(unsigned x=0;x<64;x++)if(!(x&a)){W face=0;for(unsigned y=0;y<64;y++)if((y&~a)==x)face|=W(1)<<y;r.faces.push_back(face);}
    tests.push_back(r);
 }
 unsigned n;scanf("%u",&n);std::vector<W> other(n);for(auto& z:other){unsigned long long v;scanf("%llx",&v);z=v;}
 int i;unsigned long long mask;
 while(scanf("%d %llx",&i,&mask)==2){
    int hits=0;std::vector<std::vector<unsigned>> lower;
    for(auto& t:tests){lower.emplace_back();for(W c:t.faces)lower.back().push_back(gather(mask,c));}
    for(W z:other){
        unsigned j=0;for(;j<tests.size();j++){
            auto&t=tests[j];int sum=0;for(unsigned v=0;v<t.faces.size();v++){
                int key=lower[j][v]|(gather(z,t.faces[v])<<(1<<(t.d-1)));
                sum+=cap[t.d][key];
            }
            if(sum<85*t.d)break;
        }
        if(j==tests.size()){hits++;printf("%d %016llx\n",i,(unsigned long long)z);}
    }
    fprintf(stderr,"row %d open %d\n",i,hits);
 }
}

// Upper bounds for two horizontal Q5 layers given their missing verticals.
// For each axis take both Q4 slices. Every horizontal edge is counted four times.
#include <array>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <immintrin.h>
#include <limits>
int main(int argc, char**argv){
    if(argc!=2) return 2;
    std::ifstream in(argv[1]);
    std::array<int,65536> cap{};
    for(int d=1;d<=4;++d)
        for(unsigned j=0;j<(1u<<(1<<d));++j)
            if(!(in>>cap[j])) return 3;
    const auto start=std::chrono::steady_clock::now();
    for(int k=0;k<=8;k++){
        uint64_t mask=(1ull<<k)-1, count=0, ties=0;
        int best=-1;
        do{
            if(k==0 || (mask&1)){ // translate any nonempty hole set to contain vertex 0
                int fac=0;
                for(int j=0;j<5;++j){
                    unsigned side=0xffffffffu / ((1u<<(1<<j))+1u);
                    fac+=cap[_pext_u32((uint32_t)mask,side)]+cap[_pext_u32((uint32_t)mask,~side)];
                }
                int bound=std::min({112,100+k,80+5*k,fac/4});
                count++;
                if(bound>best){best=bound;ties=0;}
                if(bound==best)ties++;
            }
            if(k==0)break;
            const uint64_t low=mask&-mask, next=mask+low;
            mask=next|(((mask^next)/low)>>2);
        }while(mask<(1ull<<32));
        std::printf("%d %llu %d %llu\n",k,(unsigned long long)count,best,(unsigned long long)ties);
    }
    std::fprintf(stderr,"wall %.4f\n",std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());
}

/* Canonical Q7 representatives with the unique axis of size 38 placed last. */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
using W=uint64_t;using Graph=std::array<W,7>;
unsigned inflate(unsigned x,int k){unsigned low=(1u<<k)-1;return (x&low)|((x&~low)<<1);}
unsigned deflate(unsigned x,int k){unsigned low=(1u<<k)-1;return (x&low)|((x>>(k+1))<<k);}
int main(){Graph g;std::map<Graph,std::pair<int,int>> out;
    while(std::cin>>g[0]){
        for(int k=1;k<7;k++)std::cin>>g[k];Graph best{};best.fill(~W(0));int mult=0;
        std::array<int,6> p{0,1,2,3,4,5};
        do{
            bool ok=true;for(int k=0;k<6;k++)if(std::popcount(g[k])!=(p[k]<3?42:46))ok=false;
            if(!ok)continue;
            unsigned img[128]{};for(unsigned x=1;x<128;x++){int k=std::countr_zero(x);img[x]=img[x&(x-1)]|(1u<<(k==6?6:p[k]));}
            for(unsigned t=0;t<128;t++){
                Graph h{};for(int k=0;k<7;k++){int j=k==6?6:p[k];
                    for(W w=g[k];w;w&=w-1){unsigned x=inflate(std::countr_zero(w),k);
                        h[j]|=W(1)<<deflate(img[x]^t,j);}}
                if(h<best){best=h;mult=1;}else if(h==best)mult++;
            }
        }while(std::next_permutation(p.begin(),p.end()));
        if(!mult||92160%mult)std::abort();auto& r=out[best];if(r.second&&r.first!=mult)std::abort();
        r.first=mult;r.second++;
    }
    for(auto& [w,r]:out){for(W v:w)std::cout<<v<<" ";std::cout<<92160/r.first<<" "<<r.second<<"\n";}
}

// Translations and all coordinate permutations of the six address bits.
#include <array>
#include <bit>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
using W=uint64_t;
int main(){
    W w,mask[6]={};for(unsigned j=0;j<6;j++)for(unsigned i=0;i<64;i++)if(!(i>>j&1))mask[j]|=W(1)<<i;
    while(std::cin>>w){
        std::array<int,6> e,sorted,p{0,1,2,3,4,5};for(int& n:e)std::cin>>n;
        sorted=e;std::sort(sorted.begin(),sorted.end());W best=~W(0);
        do{
            bool fits=true;for(int j=0;j<6;j++)fits &= sorted[p[j]]==e[j];if(!fits)continue;
            W y=0;for(W a=w;a;a&=a-1){unsigned x=std::countr_zero(a),z=0;for(int j=0;j<6;j++)z|=((x>>j)&1)<<p[j];y|=W(1)<<z;}
            std::array<W,64> yv;yv[0]=y;for(unsigned t=1;t<64;t++){
                int j=std::countr_zero(t);W z=yv[t&(t-1)];yv[t]=((z&mask[j])<<(1<<j))|((z>>(1<<j))&mask[j]);}
            best=std::min(best,*std::min_element(yv.begin(),yv.end()));
        }while(std::next_permutation(p.begin(),p.end()));
        std::cout<<best;for(int x:sorted)std::cout<<' '<<x;std::cout<<'\n';
    }
}

// Search 14-hole masks of physically realized 296-edge layers. No orbit subtraction.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using namespace std;using U=uint64_t;
struct Cell{U mask;array<unsigned char,256> f;};
struct Chart{int demand;array<Cell,8> cells;};
int extract(U x,U mask){
#ifdef __BMI2__
    return _pext_u64(x,mask);
#else
    int k=0,z=0;while(mask){if(mask&-mask&x)z|=1<<k;++k;mask&=mask-1;}return z;
#endif
}
int main(){
    vector<array<Chart,20>> roots(20);
    for(auto& root:roots)for(auto& chart:root){cin>>chart.demand;
        for(auto& c:chart.cells){cin>>c.mask;for(auto& v:c.f){int x;cin>>x;v=x;}}}
    int n;cin>>n;vector<U> masks(n);for(auto& h:masks)cin>>h;
    array<int,20> best;best.fill(-1000);array<array<U,4>,20> witness{};
    int perm_no=0;array<int,3> a{0,1,2},b{3,4,5};long long visits=0;
    do{do{
        array<int,6> p{a[0],a[1],a[2],b[0],b[1],b[2]};array<int,64> image{};
        for(int x=1;x<64;x++)image[x]=image[x&(x-1)]|(1<<p[countr_zero((unsigned)x)]);
        for(int j=0;j<n;j++){
            U rotated=0;for(U bits=masks[j];bits;bits&=bits-1)rotated|=U(1)<<image[countr_zero(bits)];
            // Translation on the low six coordinates. Reflecting the seventh does not change heavy holes.
            const U mask[6]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
            for(int t=0;t<64;t++){
                if(t){int h=countr_zero((unsigned)t),k=1<<h;rotated=((rotated&mask[h])<<k)|((rotated>>k)&mask[h]);}
                ++visits;
                for(int i=0;i<20;i++){
                    int gap=1000;for(auto& ch:roots[i]){
                        int total=-ch.demand;for(auto& c:ch.cells)total+=c.f[extract(rotated,c.mask)];
                        gap=min(gap,total);if(gap<=best[i])break;
                    }
                    if(gap>best[i]){best[i]=gap;witness[i]={(U)j,(U)perm_no,(U)(t^(t>>1)),rotated};}
                }
            }
        }
        perm_no++;
    }while(next_permutation(b.begin(),b.end()));}while(next_permutation(a.begin(),a.end()));
    for(int i=0;i<20;i++){cout<<i<<' '<<best[i];for(U x:witness[i])cout<<' '<<x;cout<<'\n';}
    cerr<<visits<<'\n';
}

// A Q7 even endpoint is stored by its low six bits. The high bit is its parity.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using Bank=array<U,7>;
constexpr U mask[6]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
inline U movebit(U x,int d){if(d==6)return x;int k=1<<d;return ((x&mask[d])<<k)|((x>>k)&mask[d]);}
int matching(const Bank& a,const Bank& b,int threshold,Bank* witness=nullptr){
 Bank common,m;U E=~U(0),O=~U(0);
 for(int d=0;d<7;d++){
    common[d]=a[d]&b[d];m[d]=common[d]&E&movebit(O,d);E^=m[d];O^=movebit(m[d],d);
 }
 int n=64-popcount(E);
 while(n<threshold){
    U frontier=E,seen=0;Bank prev{};U end=0;
    while(frontier&&!end){
        U reached=0;
        for(int d=0;d<7;d++){U hit=movebit(frontier&common[d],d)&~seen;seen|=hit;prev[d]|=hit;reached|=hit;}
        end=reached&O;frontier=0;
        if(!end)for(int d=0;d<7;d++)frontier|=movebit(reached,d)&m[d];
    }
    if(!end)break;
    end&=-end;O^=end;
    while(true){
        int d=0;while(!(prev[d]&end))d++;U x=movebit(end,d);int p=0;while(p<7&&!(m[p]&x))p++;
        m[d]|=x;
        if(p==7){E^=x;break;}m[p]^=x;end=movebit(x,p);
    }
    n++;
 }
 if(witness)*witness=m;
 return n;
}

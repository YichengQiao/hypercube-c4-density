// Reproducible fully odd Q7 layers from vertex switches of the prefix parity field.
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
using namespace std;
uint64_t r=0x60853ed9ae370c47ULL;
uint64_t nextbit(){r^=r<<13;r^=r>>7;r^=r<<17;return r;}
int main(){
 int peak=0;array<int,128> s{},best{};
 for(int start=0;start<600;start++){
    for(int x=0;x<128;x++)s[x]=nextbit()&1;
    array<int,128> d{};int n=0;
    auto selected=[&](int x,int i){return (popcount(unsigned(x&((1<<i)-1)))^s[x]^s[x^(1<<i)])&1;};
    for(int x=0;x<128;x++)for(int i=0;i<7;i++)if(!(x>>i&1)&&selected(x,i)){n++;d[x]++;d[x^(1<<i)]++;}
    for(int step=0;step<10000;step++){
        int x=nextbit()&127, delta=7-2*d[x],q=step/1000;
        uint64_t t=nextbit()&65535;
        if(delta<0 && (q>=9 || t>(delta==-1?20000/(q+1):delta==-3?2700/((q+1)*(q+1)):delta==-5?85/(q+1):2)))continue;
        for(int i=0;i<7;i++){int y=x^(1<<i);d[y]+=selected(x,i)?-1:1;}s[x]^=1;d[x]=7-d[x];n+=delta;
        if(n>peak){peak=n;best=s;}
        if(peak>=304)break;
    }
    if(peak>=304){cout<<start<<' ';break;}
 }
 cout<<peak<<' ';for(int b:best)cout<<b;cout<<'\n';
}

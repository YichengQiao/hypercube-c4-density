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
struct Small {int v=65,t=0,axis=-1;array<int,7> p{};};
int main(){
 int count;cin>>count;Bank base;for(auto& b:base)cin>>b;
 vector<Bank> lo(count);
 for(auto& a:lo)for(auto& b:a)cin>>b;
 array<int,7> z{0,1,2,3,4,5,6};
 vector<array<Small,2>> records(count);
 vector<long long> nA(count),heavyA(count);
 do{
    array<int,64> table{};
    for(int q=0;q<64;q++){
        int x=q|((popcount(unsigned(q))&1)<<6);
        for(int i=0;i<7;i++)if(x>>i&1)table[q]|=(1<<z[i])&63;
    }
    for(int k=0;k<count;k++){
        auto& rec=records[k];
        Bank b[2]{};array<int,7> spectrum{};
        for(int i=0;i<7;i++){
            int d=z[i];
            for(U w=lo[k][i];w;w&=w-1)b[0][d]|=U(1)<<table[countr_zero(w)];
            b[1][d]=movebit(b[0][d],d);spectrum[d]=popcount(base[d])+popcount(lo[k][i]);
        }
        int heavy=-1,mult=0;
        if(*min_element(spectrum.begin(),spectrum.end())>=85){
            for(int i=0;i<7;i++)if(spectrum[i]>=88){heavy=i;mult++;}
        }
        if(mult){nA[k]+=128;heavyA[k]+=128*mult;}
        for(unsigned u=0;u<64;u++){
            if(u){int d=countr_zero(u);for(auto& bs:b)for(auto& v:bs)v=movebit(v,d);}
            int g=u^(u>>1);
            for(int par=0;par<2;par++){
                int threshold=rec[mult?1:0].v;
                int val=matching(base,b[par],threshold);
                for(int c=0;c<=int(mult!=0);c++)if(val<rec[c].v){
                    rec[c]={val,g|((par^(popcount(unsigned(g))&1))<<6),c?heavy:-1,z};
                }
            }
        }
    }
 }while(next_permutation(z.begin(),z.end()));
 for(int k=0;k<count;k++){
    cout<<nA[k]<<' '<<heavyA[k];
    for(auto& r:records[k]){cout<<' '<<r.v<<' '<<r.t<<' '<<r.axis;for(int d:r.p)cout<<' '<<d;}
    cout<<'\n';
 }
 return 0;
}

// Anisotropic vertex-switch search. Integer acceptance thresholds and a fixed xorshift64 seed.
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
using namespace std;using U=uint64_t;
U state=0x640302c017b3ULL;
U draw(){state^=state<<13;state^=state>>7;state^=state<<17;return state;}
int main(int argc,char**argv){
    int starts=argc>1?atoi(argv[1]):400;int limit=argc>2?atoi(argv[2]):256;
    const array<int,7> target{43,43,43,39,39,39,50};int peak=0,besttotal=0;set<array<U,2>> found;
    int attempt=0;long long visits=0;
    for(;attempt<starts&&(int)found.size()<limit;attempt++){
        array<uint8_t,128> g{},b{};array<int,7> counts{};int n=0;
        for(auto& x:b)x=draw()&1;
        for(int x=0;x<128;x++)for(int d=0;d<7;d++)if(!(x>>d&1)){
            int y=x^(1<<d);if((popcount((unsigned)x&((1u<<d)-1))^b[x]^b[y])&1){
                g[x]|=1<<d;g[y]|=1<<d;counts[d]++;n++;}}
        for(int step=0;step<16000;step++){
            int x=draw()&127,q=step/1600,signs=g[x];int score=0;
            for(int d=0;d<7;d++){
                bool on=(signs>>d)&1;int sign=on?-1:1;
                score+=sign*((counts[d]<target[d]||(counts[d]==target[d]&&on)?7:0)+2);
            }
            if(score<0){
                const int cut[]={50000,42000,35000,29000,23000,19000,14500,11000,8000,5800,4000,2800,2000,1400,950,650,
                    450,310,210,145,100,70,50,33,23,15,10,7,4,3,2,1};
                int cost=-score;int threshold=(cost<=32?cut[cost-1]:1);
                threshold/=(1+q/2);if(cost>8)threshold/=(1+q);if((draw()&65535)>=unsigned(threshold))continue;
            }
            b[x]^=1;g[x]^=127;int cap=0;
            for(int d=0;d<7;d++){
                g[x^(1<<d)]^=1<<d;int sign=1-2*((signs>>d)&1);counts[d]+=sign;n+=sign;cap+=min(counts[d],target[d]);
            }
            peak=max(peak,cap);besttotal=max(besttotal,n);
            if(cap!=296)continue;visits++;
            array<U,2> key{};for(int v=0;v<128;v++)if(b[v]^b[0])key[v>>6]|=U(1)<<(v&63);
            if(found.insert(key).second){cout<<key[0]<<' '<<key[1];for(int c:counts)cout<<' '<<c;cout<<'\n';}
            if((int)found.size()==limit)break;
        }
    }
    cerr<<attempt<<' '<<found.size()<<' '<<visits<<' '<<peak<<' '<<besttotal<<'\n';
}

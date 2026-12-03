// Exact odd-face gauge enumeration, for an actual target H and all six actual column counts.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using U=uint64_t;
int main(){
    int id;U holes;std::array<int,6> target;
    struct Edge{int x,y,i,sgn;};
    std::vector<Edge> edges;
    for(int x=0;x<64;++x)for(int i=0;i<6;++i)if(!(x&(1<<i)))edges.push_back({x,x^(1<<i),i,1-2*(std::popcount(unsigned(x% (1<<i)))%2)});
    while(std::cin>>id>>holes){
        for(int& x:target)std::cin>>x;
        if(std::popcount(holes)!=12)return 2;
        bool valid=true;for(int x:target)valid&=(x%2)==0;
        if(!valid)continue;  // 32 vertical square parities make each light column even.
        int S[64]={},v[64]={},xs[12],z=0;
        for(int x=0;x<64;++x)if(holes>>x&1){xs[z++]=x;S[x]=1;}
        for(auto e:edges){v[e.y]+=S[e.x]*e.sgn;v[e.x]+=S[e.y]*e.sgn;}
        for(int n=0;n<2048;++n){
            if(n){const int x=xs[std::countr_zero((unsigned)n)];S[x]*=-1;
                for(int i=0;i<6;++i)v[x^(1<<i)]+=2*S[x]*(1-2*(std::popcount(unsigned(x% (1<<i)))%2));}
            U pos=0,tie=0;int gain=0;
            for(int x=0;x<64;++x){
                if(holes>>x&1){if(S[x]>0)pos|=U(1)<<x;}
                else{gain+=std::abs(v[x]);if(v[x]>0)pos|=U(1)<<x;if(v[x]==0)tie|=U(1)<<x;}
            }
            // The general 52-column theorem bounds every odd gauge, including this maximizing one.
            if(gain>56)return 3;
            if(gain<56)continue;
            for(U free=tie;;free=(free-1)&tie){
                U s=pos|free;std::array<int,6> count{};std::array<U,6> word{};
                int k=0;
                for(auto e:edges){
                    bool low=(e.sgn>0)^bool((s>>e.x^s>>e.y)&1);
                    bool high=low^!bool((holes>>e.x^holes>>e.y)&1);
                    if(low){word[k/64]|=U(1)<<(k%64);++count[e.i];}++k;
                    if(high){word[k/64]|=U(1)<<(k%64);++count[e.i];}++k;
                }
                if(count==target){
                    std::printf("%d",id);for(U w:word)std::printf(" %llu",(unsigned long long)w);std::printf("\n");
                }
                if(!free)break;
            }
        }
    }
}


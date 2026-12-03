// Independent 5+1 coordinate-cut catalogue with all physical cube slices precomputed.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <immintrin.h>
#include <set>
#include <unordered_set>
#include <vector>
using U=uint64_t;
using M=uint32_t;
struct Slice{int axes;std::vector<U> words;};
int cost[5][65536]; std::vector<M> halves[9];
int bounds[]={80,85,90,95,100,101,104,107,108};
std::vector<U> slices(int n,int axes){
    std::vector<U> words;
    for(int b=0;b<(1<<n);++b)if(!(b&axes)){
        U w=0;for(int y=0;y<(1<<n);++y)if((y&~axes)==b)w|=U(1)<<y;
        words.push_back(w);
    }
    return words;
}
std::vector<U> coordinates;
void candidates(int pos,int remaining,M mask,int k){
    if(remaining){for(int x=pos;x<=32-remaining;++x)candidates(x+1,remaining-1,mask|(M(1)<<x),k);return;}
    int a=0;
    for(U w:coordinates)a+=cost[4][_pext_u32(mask,w)];
    if(a>=4*bounds[k])halves[k].push_back(mask);
}
std::vector<M> representatives(const std::vector<M>& words){
    std::unordered_set<M> visited;std::vector<M> chose;
    for(M w:words){
        if(visited.count(w))continue;
        M best=~M(0);std::array<int,5> order{0,1,2,3,4};
        do{
            int mapped[8],n=0;
            for(M a=w;a;a&=a-1){
                int x=std::countr_zero(a),y=0;
                for(int i=0;i<5;++i)y|=((x>>order[i])&1)<<i;
                mapped[n++]=y;
            }
            for(int shift=0;shift<32;++shift){
                M b=0;for(int j=0;j<n;++j)b|=M(1)<<(mapped[j]^shift);
                best=std::min(best,b);visited.insert(b);
            }
        }while(std::next_permutation(order.begin(),order.end()));
        chose.push_back(best);
    }
    if(visited.size()!=words.size())std::abort();
    return chose;
}
int main(){
    for(int n=1;n<=4;++n)
        for(int m=0;m<(1<<(1<<n));++m)if(std::scanf("%d",&cost[n][m])!=1)return 2;
    for(int i=0;i<5;++i)for(U w:slices(5,31^(1<<i)))coordinates.push_back(w);
    for(int k=4;k<=8;++k)candidates(0,k,0,k);
    std::vector<Slice> families;
    for(int n=4;n>=1;--n)for(int axes=1;axes<64;++axes)if(std::popcount((unsigned)axes)==n)families.push_back({axes,slices(6,axes)});
    std::vector<std::array<int,6>> profiles;
    for(int a=41;a<=44;++a)for(int b=a;b<=44;++b)for(int c=b;c<=44;++c)
    for(int d=c;d<=44;++d)for(int e=d;e<=44;++e){
        if(a+b+c+d+e==208){
            std::array<int,6> v{a,b,c,d,e,41};
            do{profiles.push_back(v);}while(std::next_permutation(v.begin(),v.begin()+5));
        }
    }
    for(int k=4;k<=6;++k){
        auto part=representatives(halves[k]);
        for(M lo:part)for(M hi:halves[12-k]){
            U H=lo|(U(hi)<<32);
            // A bit in the survivor mask is a particular ORDERED six-vector.
            U possible=(U(1)<<profiles.size())-1;
            for(const auto &sf:families){
                int cap=0;const int n=std::popcount((unsigned)sf.axes);
                for(U w:sf.words)cap+=cost[n][_pext_u64(H,w)];
                U remaining=possible;
                while(remaining){
                    int id=std::countr_zero(remaining);remaining &=remaining-1;
                    int need=0;for(int i=0;i<6;++i)if(sf.axes&(1<<i))need+=profiles[id][i];
                    if(need>cap)possible &=~(U(1)<<id);
                }
                if(!possible)break;
            }
            while(possible){
                int j=std::countr_zero(possible);possible&=possible-1;
                std::printf("%llu",(unsigned long long)H);for(int x:profiles[j])std::printf(" %d",x);std::printf("\n");
            }
        }
        std::fprintf(stderr,"%d %zu %zu %zu\n",k,halves[k].size(),part.size(),halves[12-k].size());
    }
}


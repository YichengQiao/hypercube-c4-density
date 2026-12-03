// Independent conditional capacities by splitting along the heavy bit into two 20-variable charts.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <set>
#include <unordered_map>
#include <vector>
using U=std::uint32_t;using L=std::uint64_t;
constexpr int count=1<<20,all=count-1;
int insert(int x,int k){int b=(1<<k)-1;return (x&b)|((x&~b)<<1);}
int slot(int x,int k){return k*4+(x&((1<<k)-1))+((x>>(k+1))<<k);}
std::array<int,256> induced;
std::vector<unsigned> cube;
void init(){
    std::vector<int> squares;
    for(int j=0;j<3;j++)for(int k=0;k<j;k++)for(int x=0;x<8;x++)if(!(x&((1<<j)|(1<<k))))
        squares.push_back((1<<slot(x,j))|(1<<slot(x,k))|(1<<slot(x^(1<<j),k))|(1<<slot(x^(1<<k),j)));
    for(int q=0;q<4096;q++){bool safe=true;for(int s:squares)if((s&q)==s)safe=false;if(safe)cube.push_back(q);}
    for(int x=0;x<256;x++)for(int i=0;i<12;i++){
        int j=i/4,a=insert(i%4,j),b=a^(1<<j);
        if((x>>a&1)&&(x>>b&1))induced[x]|=1<<i;
    }
}
// For an already known bottom Q3, an upper Q3 word T and eight join bits J
// are legal iff T is square-free and no edge of bottom intersect T lies in J.
struct Half{
    std::vector<unsigned char> cap;
    std::array<std::vector<int>,21> layers;int max=0;
    Half(int b):cap(count,0){
        for(int j=0;j<256;j++)for(int t:cube)if(!(induced[j]&b&t)){
            int state=t|(j<<12),size=std::popcount((unsigned)state);layers[size].push_back(state);cap[state]=size;
            max=std::max(max,size);
        }
        // Downward closure: the largest admissible subword of each available mask.
        for(int shift=1;shift<count;shift*=2)
            for(int m=0;m<count;m+=2*shift)for(int z=0;z<shift;z++)cap[m+shift+z]=std::max(cap[m+shift+z],cap[m+z]);
    }
};
std::unordered_map<int,std::unique_ptr<Half>> halves;
Half& get(int b){auto& q=halves[b];if(!q)q=std::make_unique<Half>(b);return *q;}
int split(U w,int s){
    int v=0;for(int k=0;k<3;k++)v|=((w>>(8*k+4*s))&15)<<(4*k);
    return v;
}
L combine(int a,int b){
    L v=0;for(int j=0;j<3;j++)v|=L(((a>>(4*j))&15)|(((b>>(4*j))&15)<<4))<<(8*j);
    return v|(L(a>>12)<<24)|(L(b>>12)<<32);
}
int main(){
    init();int queries;std::cin>>queries;
    while(queries--){
        U w;int h,target,list;std::cin>>w>>h>>target>>list;
        Half &a=get(split(w,0)),&b=get(split(w,1));int he=255^h;
        int banned=induced[he]|((int(w>>24)&he)<<12);
        bool reached=false;std::vector<L> signatures;
        for(int k=a.max;k>=0 && k+b.max>=target;k--)for(int v:a.layers[k]){
            int left=target-k;int forbid=v&banned;int max=b.cap[all^forbid];
            if(max>left)std::abort();
            if(max<left)continue;reached=true;
            if(list)for(int u:b.layers[left])if(!(u&forbid))signatures.push_back(combine(v,u));
        }
        if(!reached)std::abort();
        if(list){std::sort(signatures.begin(),signatures.end());if(std::adjacent_find(signatures.begin(),signatures.end())!=signatures.end())std::abort();
            std::cout<<w<<" "<<h;for(L p:signatures)std::cout<<" "<<p;std::cout<<"\n";}
    }
}

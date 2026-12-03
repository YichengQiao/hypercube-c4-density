// Canonical code from translated directional radial profiles of edges.
// Full or marked B6 orbits and canonical B5 hole masks are separate operations.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using U=std::uint32_t;using G=std::array<U,6>;using Axes=std::array<int,6>;
int addr(int x,int k){return ((x>>(k+1))<<k)|(x&((1<<k)-1));}
int expand(int v,int k){return ((v>>k)<<(k+1))|(v&((1<<k)-1));}
struct Iso6{
 U shells[32][6]{};std::vector<Axes> pp;std::vector<std::array<int,64>> points;
 Iso6(){for(int x=0;x<32;x++)for(int y=0;y<32;y++)shells[x][std::popcount(unsigned(x^y))]|=U(1)<<y;
    Axes p={0,1,2,3,4,5};do{std::array<int,64> mov{};for(int v=1;v<64;v++)mov[v]=mov[v&(v-1)]|(1<<p[std::countr_zero(unsigned(v))]);
        pp.push_back(p);points.push_back(mov);}while(std::next_permutation(p.begin(),p.end()));
 }
 std::pair<G,int> key(const G& w,unsigned marked){
    G minProfile,best;minProfile.fill(~U(0));best.fill(~U(0));int mult=0;
    for(int x=0;x<64;x++){
        G radial;
        for(int k=0;k<6;k++){U h=(marked>>k&1);int base=addr(x,k);
            for(int j=0;j<6;j++)h=h*16+std::popcount(w[k]&shells[base][j]);radial[k]=h;}
        G sorted=radial;std::sort(sorted.begin(),sorted.end());
        if(sorted>minProfile)continue;if(sorted<minProfile){minProfile=sorted;best.fill(~U(0));mult=0;}
        // Sorting puts marked axes at the end, irrespective of their input positions.
        for(unsigned i=0;i<pp.size();i++){
            const auto& pi=pp[i];bool ok=true;for(int k=0;k<6;k++)if(sorted[pi[k]]!=radial[k]){ok=false;break;}
            if(!ok)continue;
            G image{};for(int k=0;k<6;k++)for(U b=w[k];b;b&=b-1){
                int y=expand(std::countr_zero(b),k);int pos=addr(points[i][x^y],pi[k]);image[pi[k]]|=U(1)<<pos;}
            if(image<best){best=image;mult=1;}else if(image==best)mult++;
        }
    }
    if(!mult||46080%mult)std::abort();return {best,(marked?2304:46080)/mult};
 }
};
struct Hole5{
 using T=std::array<std::array<U,256>,4>;std::vector<T> maps;std::map<U,U> cache;
 Hole5(){std::array<int,5> p={0,1,2,3,4};do{for(int x=0;x<32;x++){
    T t{};int vertex[32]={};for(int v=1;v<32;v++)vertex[v]=vertex[v&(v-1)]|(1<<p[std::countr_zero((unsigned)v)]);
    for(int k=0;k<4;k++)for(int s=1;s<256;s++)
      t[k][s]=t[k][s&(s-1)]|(U(1)<<(x^vertex[8*k+std::countr_zero(unsigned(s))]));
    maps.push_back(t);
 }}while(std::next_permutation(p.begin(),p.end()));}
 U key(U w){auto it=cache.find(w);if(it!=cache.end())return it->second;U best=~U(0);
    for(const auto& t:maps)best=std::min(best,t[0][w&255]|t[1][(w>>8)&255]|t[2][(w>>16)&255]|t[3][w>>24]);
    return cache[w]=best;
 }
};
bool has(const G&g,int x,int j){return (g[j]>>addr(x,j))&1;}
int main(){
 Iso6 iso;Hole5 holes;int n,tag;G g;
 while(std::cin>>tag>>n){
    for(auto &v:g)std::cin>>v;
    auto [key,size]=iso.key(g,tag==3?7:0);
    auto print=[&](const G& h,int orbit){for(U u:h)std::cout<<u<<" ";std::cout<<orbit<<" ";};
    print(key,size);
    if(tag==1){
        G add=g;for(int i=0;i<6;i++)for(int j=0;j<i;j++)for(int x=0;x<64;x++)if((x&((1<<i)|(1<<j)))==0){
            int k=has(g,x,i)+has(g,x,j)+has(g,x^(1<<i),j)+has(g,x^(1<<j),i);if(k==4)std::abort();
            if(k==3){add[i]|=U(1)<<addr(x,i);add[j]|=U(1)<<addr(x,j);
                add[j]|=U(1)<<addr(x^(1<<i),j);add[i]|=U(1)<<addr(x^(1<<j),i);}
        }
        int ext=0;for(U w:add)ext+=32-std::popcount(w);
        std::cout<<ext<<" ";for(U w:g)std::cout<<holes.key(~w)<<" ";
        unsigned sat=0;for(int j=0;j<6;j++)if(std::popcount(g[j])==24)sat|=1<<j;
        for(unsigned s=sat;s;s=(s-1)&sat)if(std::popcount(s)==3){auto [q,z]=iso.key(g,s);print(q,z);}
    }
    std::cout<<"\n";
 }
}

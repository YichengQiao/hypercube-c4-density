// Input: actual coordinate edge order, transverse facets, marked contact orbit and label scores.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=std::uint32_t;
using L=std::int64_t;
struct Layer {U w; L z; int size; std::array<int,4> dirs{}; std::array<int,8> nbr{};};
int main(){
    std::array<int,32> x{},dir{};
    for(int i=0;i<32;i++)std::cin>>x[i]>>dir[i];
    int facets[8][32];for(auto& f:facets)for(int& e:f)std::cin>>e;
    int nr,nl; std::cin>>nr>>nl;
    std::vector<Layer> roots,labels;std::map<U,L> scores;
    for(int group=0;group<2;group++)for(int j=0;j<(group?nl:nr);j++){
        U w;L z;std::cin>>w>>z;Layer g{w,z,std::popcount(w)};
        for(int i=0;i<32;i++)if((w>>i)&1){
            int u=x[i],v=u^(1<<dir[i]);
            if(std::popcount(unsigned(u))&1)std::swap(u,v);
            g.dirs[dir[i]]++;g.nbr[u/2]|=1<<(v/2);
        }
        if(group)scores[w]=z;
        if((!group&&g.size>=20)||(group&&g.size>=22))(group?labels:roots).push_back(g);
    }
    std::array<int,256> ev{},od{};
    for(int s=1;s<256;s++){
        int i=std::countr_zero(unsigned(s)),v=2*i+(std::popcount(unsigned(i))%2);
        ev[s]=ev[s&(s-1)]|(1<<v);od[s]=od[s&(s-1)]|(1<<(v^1));
    }
    std::array<L,3> best{-10000000000LL,-10000000000LL,-10000000000LL};
    std::array<int,3> count{},all{};
    for(auto const& a:roots)for(auto const& b:labels){
        int h=a.size+b.size;
        if(a.size>b.size||h<44)continue;
        int hi=56-h,lo=54-h;
        for(int d=0;d<4;d++)hi=std::min(hi,a.dirs[d]+b.dirs[d]);
        if(lo>hi)continue;
        int forb[256]{};
        for(int s=0;s<256;s++){
            if(s){int i=std::countr_zero(unsigned(s));forb[s]=forb[s&(s-1)]|(a.nbr[i]&b.nbr[i]);}
            int k=std::popcount(unsigned(s)),avail=255^forb[s];
            if(k>hi||k+std::popcount(unsigned(avail))<lo)continue;
            for(int t=avail;;t=(t-1)&avail){
                int v=k+std::popcount(unsigned(t));
                if(lo<=v&&v<=hi){
                    int i=h+v-54;all[i]++;
                    U words[]={a.w,b.w,U(ev[s]|od[t])};
                    L z=a.z+b.z;bool ok=true;
                    for(auto& f:facets){
                        U m=0;for(int j=0;j<32;j++)m|=((words[f[j]/32]>>(f[j]%32))&1u)<<j;
                        auto hit=scores.find(m);if(hit==scores.end()){ok=false;break;}z+=hit->second;
                    }
                    if(ok){count[i]++;best[i]=std::max(best[i],z);}
                }
                if(!t)break;
            }
        }
    }
    for(int j=0;j<3;j++)std::cout<<54+j<<" "<<all[j]<<" "<<count[j]<<" "<<best[j]<<"\n";
}

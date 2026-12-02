// Reconstruct the 557 high Q5 orbits entirely from Boolean Q3 masks.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main inherited_detector_example
#include "../global/layers107.cpp"
#undef main
#pragma GCC diagnostic pop
#include <map>
int main(){
    Cube q3(3),q4(4),q5(5);
    std::set<I> r3,l3,r4,l4;
    for(I w=0;w<4096;w++)if(q3.free(w)){
        if(std::popcount(w)>=6)r3.insert(q3.rep(w));
        if(std::popcount(w)>=8)l3.insert(w);
    }
    std::set<I> raw4;
    lift(q3,q4,r3,l3,20,[&](W w){raw4.insert(I(w));});
    for(I w:raw4)r4.insert(q4.rep(w));
    for(I w:r4)if(std::popcount(w)>=22)
        for(int i=0;i<int(q4.morph.size());i++)l4.insert(q4.move(w,i));
    std::set<W> initial;
    lift(q4,q5,r4,l4,55,[&](W w){must(q5.free(w));initial.insert(w);});
    std::vector<W> raw(initial.begin(),initial.end()),minimum(raw);std::vector<int> stab(raw.size());
    for(auto& p:q5.morph){
        std::array<int,80> map{};
        for(int j=0;j<80;j++){auto [u,v]=q5.edge[j];map[j]=q5.slot[p[u]][std::countr_zero(unsigned(p[u]^p[v]))];}
        std::array<std::array<W,256>,10> look{};
        for(int j=0;j<10;j++)for(unsigned x=1;x<256;x++)look[j][x]=look[j][x&(x-1)]|(W(1)<<map[8*j+std::countr_zero(x)]);
        for(int j=0;j<int(raw.size());j++){
            W v=0,t=raw[j];for(int k=0;k<10;k++,t>>=8)v|=look[k][(unsigned)t&255];
            minimum[j]=std::min(minimum[j],v);stab[j]+=v==raw[j];
        }
    }
    std::map<W,int> reps;
    for(int j=0;j<int(raw.size());j++){
        must(stab[j]&&3840%stab[j]==0);int index=3840/stab[j];
        auto [it,ok]=reps.emplace(minimum[j],index);must(ok||it->second==index);
    }
    for(auto [w,k]:reps)std::cout<<wt(w)<<' '<<U(w)<<' '<<U(w>>64)<<' '<<k<<'\n';
    std::cerr<<r4.size()<<' '<<l4.size()<<' '<<initial.size()<<' '<<reps.size()<<'\n';
}

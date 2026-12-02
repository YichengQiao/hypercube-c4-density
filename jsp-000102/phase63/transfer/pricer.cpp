/* Weighted support of all actual two-layer configurations. Input edges use the
   axis-major order of local.py. The independent maximal-layer enumerator uses
   lexicographic endpoints. */
#define main unweightedReplayEntryPoint
#include "../localproof/maxima.cpp"
#undef main
#include <array>
#include <unordered_map>
#include <string>
struct Weighted {
    Cube cube{4};
    Upper cover{cube};
    std::vector<int> from, weights;
    std::array<std::array<int,256>,4> chunk{};
    std::unordered_map<M,int> costs;
    M active;
    Weighted() {
        for(int k=0;k<4;++k) for(int x=0;x<16;++x) if(!(x&bit(k))){
            auto e=std::make_pair(x,int(x|bit(k)));
            from.push_back(std::find(cube.edges.begin(),cube.edges.end(),e)-cube.edges.begin());
        }
        weights.resize(32);
    }
    int weight(M s) const {
        return chunk[0][s&255]+chunk[1][(s>>8)&255]+chunk[2][(s>>16)&255]+chunk[3][s>>24];
    }
    int tau(M s) {
        if(!s) return 0;
        auto it=costs.find(s); if(it!=costs.end()) return it->second;
        M f=cube.faces[std::countr_zero(s)]; int best=weight(cube.all);
        for(M u=f;u;u&=u-1) {
            int k=std::countr_zero(u);
            best=std::min(best,weights[k]+tau(s & ~cover.incident[k]));
        }
        costs.emplace(s,best);
        return best;
    }
    void solve(M holes) {
        active=0;
        for(int k=0;k<32;++k) {
            auto [x,y]=cube.edges[k]; if(!(holes&(bit(x)|bit(y)))) active|=bit(k);
        }
        for(int k:from) { std::cin>>weights[k]; if(weights[k]<0) std::abort(); }
        for(int j=0;j<4;++j) for(unsigned s=1;s<256;++s)
            chunk[j][s]=chunk[j][s&(s-1)]+weights[8*j+std::countr_zero(s)];
        costs.clear(); int maxA=0;
        for(M a:cube.maximal) maxA=std::max(maxA,weight(a));
        int best=-1; M win=0;
        for(M a:cube.maximal) {
            const int wa=weight(a); M excluded=a&active; int wb=weight(~excluded);
            if(wa+std::min(maxA,wb)<=best) continue;
            int val=wa+wb-tau(cover.unhit(excluded));
            if(val>best) {best=val;win=a;}
        }
        M b=~(win&active),s=cover.unhit(~b);
        while(s) {
            M f=cube.faces[std::countr_zero(s)]; bool done=false;
            for(M u=f;u;u&=u-1) {
                int k=std::countr_zero(u); M next=s&~cover.incident[k];
                if(tau(s)==weights[k]+tau(next)) { b&=~bit(k);s=next;done=true;break; }
            }
            if(!done) std::abort();
        }
        if(weight(b)+weight(win)!=best) std::abort();
        std::cout<<best<<" ";
        for(int k:from) std::cout<<int(bool(win&bit(k)))+int(bool(b&bit(k)));
        std::cout<<std::endl;
    }
};
int main(){ Weighted obj; M m; while(std::cin>>m) obj.solve(m); return 0; }

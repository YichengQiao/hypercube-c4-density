#define main upstream_main
#include "../../phase63/localproof/maxima.cpp"
#undef main
#include <set>
#include <utility>

// Enumerate only minimum transversals of the upper layer, separating the
// first removed slot on the first intact square to prevent repeated leaves.
struct Patterns {
    const Cube &c;
    Upper oracle;
    M active=0;
    int best;
    std::set<std::pair<M,M>> found;
    Patterns(const Cube &g):c(g),oracle(g){}
    void visit(M lo,M hi,M intact,M fixed,int left) {
        if(!intact) {
            if(left)std::abort();
            found.emplace(lo|hi,lo&hi);return;
        }
        if(!left || oracle.tau(intact)>left)return;
        M candidates=c.faces[std::countr_zero(intact)] & ~fixed;
        for(M choices=candidates;choices;choices&=choices-1){
            M b=choices&-choices;
            visit(lo,hi^b,intact&~oracle.incident[std::countr_zero(b)],fixed,left-1);
            fixed|=b;
        }
    }
    void enumerate(M holes,int target) {
        found.clear();active=0;best=target;
        for(int i=0;i<c.n;++i){auto [x,y]=c.edges[i];if(!(holes&(bit(x)|bit(y))))active|=bit(i);}
        for(M lower:c.maximal){
            if(card(lower)+card(c.maximal.front())<best)break;
            M blocked=lower&active;
            M upper=~blocked;
            int left=card(lower)+card(upper)-best;
            if(left<0)continue;
            M intact=oracle.unhit(blocked);int t=oracle.tau(intact);
            if(t<left)std::abort(); // the archived cap is an attained upper bound
            if(t==left)visit(lower,upper,intact,0,left);
        }
        if(found.empty())std::abort();
        std::cout<<holes<<" "<<found.size()<<"\n";
        for(auto [positive,doubled]:found)std::cout<<positive<<" "<<doubled<<"\n";
    }
};
int main(){Cube c(4);Patterns p(c);M h;int k;while(std::cin>>h>>k)p.enumerate(h,k);}

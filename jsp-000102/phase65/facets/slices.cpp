#define main front_entry
#include "../../phase63/rank2/front.cpp"
#undef main
#include <unordered_set>
#include <limits>
#include <string>
#include <cstdlib>
#include <fstream>

struct Section {
    vector<Word> cells;
};
array<Section,32> partitions;
array<vector<int>,5> capacities;

static int pack_bits(Word mask, Word cell) {
    int out=0, pos=0;
    while(cell) {
        Word bit=cell&-cell;
        if(mask&bit) out|=1<<pos;
        ++pos; cell^=bit;
    }
    return out;
}

static int six_bound(Word mask) {
    int upper[32]={};
    for(unsigned a=1;a<32;++a) {
        int dim=popcount(a);
        if(dim==5) upper[a]=min(112,100+popcount(mask));
        else for(auto cell:partitions[a].cells)
            upper[a]+=capacities[dim][pack_bits(mask,cell)];
        if(dim>1) {
            int sum=0;
            for(auto sub=a;sub;sub&=sub-1) sum+=upper[a^(sub&-sub)];
            upper[a]=min(upper[a],sum/(dim-1));
            for(unsigned sub=(a-1)&a;sub>(a^sub);sub=(sub-1)&a)
                upper[a]=min(upper[a],upper[sub]+upper[a^sub]);
        }
    }
    return 32-popcount(mask)+upper[31];
}

static Word anchor(Word mask) {
    Word best=numeric_limits<Word>::max();
    for(auto s=mask;s;s&=s-1) best=min(best,tr[countr_zero(s)](mask));
    return best;
}

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    ifstream input(argv[1]);
    for(int d=1;d<=4;++d) {
        capacities[d].resize(1<<(1<<d));
        for(int& z:capacities[d]) if(!(input>>z)) return 2;
    }
    for(int t=0;t<32;++t) {
        array<int,32> to{};
        for(int x=0;x<32;++x) to[x]=x^t;
        tr[t].setup(to);
    }
    for(unsigned a=1;a<31;++a) for(unsigned x=0;x<32;++x) if(!(x&a)) {
        Word cell=0;
        for(unsigned v=0;v<32;++v) if((v&~a)==x) cell|=Word(1)<<v;
        partitions[a].cells.push_back(cell);
    }
    array<int,5> perm={0,1,2,3,4};
    vector<WordMap> group;
    do {
        array<int,32> to{};
        for(unsigned x=1;x<32;++x) to[x]=to[x&(x-1)]|(1<<perm[countr_zero(x)]);
        WordMap action; action.setup(to); group.push_back(action);
    } while(next_permutation(perm.begin(),perm.end()));
    cout<<"0 1 "<<six_bound(0)<<" 0 1\n";
    for(int h=1;h<=atoi(argv[2]);++h) {
        unordered_set<Word> seen;
        int high=0,classes=0,ties=0;
        Word witness=0;
        auto inspect=[&](Word mask) {
            Word key=anchor(mask);
            if(seen.contains(key)) return;
            for(const auto& g:group) seen.insert(anchor(g(mask)));
            ++classes;
            int bound=six_bound(mask);
            if(bound>high) { high=bound;witness=mask;ties=0; }
            if(bound==high) ++ties;
        };
        if(h==1) inspect(1);
        else for(uint64_t w=(uint64_t(1)<<(h-1))-1;w<(uint64_t(1)<<31);w=next_set(w))
            inspect(Word((w<<1)|1));
        cout<<h<<' '<<classes<<' '<<high<<' '<<witness<<' '<<ties<<endl;
    }
}

// Enumerate downset supersets of the heavy-axis missing positions in profile A.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;
using Mask = unsigned __int128;
using std::array;
using std::vector;
constexpr int price[] = {21,15,6,-3,-9,-9,0,21};
constexpr int allowance[] = {21,15,11,9,9,11,15,21};
Mask bit(int x) { return Mask(1)<<x; }
int count(Mask m) { return std::popcount(Word(m)) + std::popcount(Word(m>>64)); }
int rankOf(int x) { return std::popcount(unsigned(x)); }
struct Plane { array<Mask,4> sector{}; int i,j; };
vector<Plane> planes;
array<Mask,7> lower{};
vector<int> triples,quads,low;
array<int,128> triId{},quadId{};
array<Word,35> shadow{};
array<array<int,35>,6> adjacent{};
std::uint64_t ideals=0, priced=0, coarse=0, feasible=0;
vector<Mask> survivors;

void combinations(int start, int left, int n, Word selected,
                  const std::function<void(Word)>& visit) {
    if (!left) { visit(selected); return; }
    for (int i=start; i+left<=n; ++i)
        combinations(i+1,left-1,n,selected|(Word(1)<<i),visit);
}

void init() {
    for (int x=0;x<128;++x) {
        int r=rankOf(x);
        if(r<=2)low.push_back(x);
        if(r==3){triId[x]=triples.size();triples.push_back(x);}
        if(r==4){quadId[x]=quads.size();quads.push_back(x);}
        for(int i=0;i<7;++i) if(!(x&(1<<i))) lower[i]|=bit(x);
    }
    for(int i=0;i<7;++i)for(int j=i+1;j<7;++j) {
        Plane p{};p.i=i;p.j=j;
        for(int x=0;x<128;++x) p.sector[((x>>i)&1)*2+((x>>j)&1)]|=bit(x);
        planes.push_back(p);
    }
    for(int q=0;q<35;++q) {
        for(int t=0;t<35;++t)if((triples[t]&quads[q])==triples[t]) shadow[q]|=Word(1)<<t;
        for(int i=0;i<6;++i) {
            int x=quads[q];
            if(((x>>i)^(x>>(i+1)))&1)x^=3<<i;
            adjacent[i][q]=quadId[x];
        }
    }
}
Word transport(Word family,int i) {
    Word r=0;
    while(family){int q=std::countr_zero(family); family&=family-1; r|=Word(1)<<adjacent[i][q];}
    return r;
}
bool capacity(Mask holes,bool internal) {
    array<Mask,7> inside{};
    if(internal) for(int k=0;k<7;++k) {
        inside[k]=holes & (holes>>(1<<k)) & lower[k];
        if(count(inside[k])>19)return false;
    }
    for(auto& p:planes) {
        int total=0;
        for(Mask sector:p.sector) {
            int u=count(holes&sector);
            int top=112+4*u;
            if(internal && top>=116 && u<9) {
                for(int k=0;k<7;++k) if(k!=p.i && k!=p.j)
                    top-=count(inside[k]&sector);
            }
            total+=std::min({132,144-u,top});
        }
        if(total<513)return false;
    }
    return true;
}
void examine(Word qs,Word ts) {
    ++ideals;
    vector<int> vertices=low;
    for(int i=0;i<35;++i) {
        if(ts&(Word(1)<<i))vertices.push_back(triples[i]);
        if(qs&(Word(1)<<i))vertices.push_back(quads[i]);
    }
    Mask down=0;int sum=0;
    for(int x:vertices){down|=bit(x);sum+=price[rankOf(x)];}
    if(vertices.size()!=43)std::abort();
    // The highest possible remaining allowances occur at lowest rank through rank four.
    std::stable_sort(vertices.begin(),vertices.end(),[](int a,int b){
        return allowance[rankOf(a)]>allowance[rankOf(b)];});
    for(int a=0;a<41;++a) {
        const int qa=allowance[rankOf(vertices[a])];
        if(3*qa<sum-147)break;
        for(int b=a+1;b<42;++b) {
            int qb=allowance[rankOf(vertices[b])];
            if(qa+2*qb<sum-147)break;
            for(int c=b+1;c<43;++c) {
                if(qa+qb+allowance[rankOf(vertices[c])]<sum-147)break;
                ++priced;
                Mask holes=down^bit(vertices[a])^bit(vertices[b])^bit(vertices[c]);
                if(!capacity(holes,false))continue;
                ++coarse;
                if(capacity(holes,true)){
                    ++feasible;
                    if(survivors.size()<10)survivors.push_back(holes);
                }
            }
        }
    }
}
void represent(Word qs) {
    Word req=0;
    for(int i=0;i<35;++i)if(qs&(Word(1)<<i))req|=shadow[i];
    int need=14-std::popcount(qs)-std::popcount(req);
    if(need<0)return;
    vector<int> free;
    for(int i=0;i<35;++i)if(!(req&(Word(1)<<i)))free.push_back(i);
    combinations(0,need,free.size(),0,[&](Word raw) {
        Word ts=req;
        while(raw){int j=std::countr_zero(raw);raw&=raw-1;ts|=Word(1)<<free[j];}
        examine(qs,ts);
    });
}
int main(){
    init();
    for(int n=2;n<=4;++n) {
        std::unordered_set<Word> seen;
        int reps=0;
        combinations(0,n,35,0,[&](Word mask){
            if(!seen.insert(mask).second)return;
            vector<Word> queue{mask};
            for(std::size_t j=0;j<queue.size();++j)
                for(int k=0;k<6;++k){
                    Word w=transport(queue[j],k);
                    if(seen.insert(w).second)queue.push_back(w);
                }
            ++reps;represent(mask);
        });
        std::cout<<"n4 "<<n<<" representatives "<<reps<<" labelled "<<seen.size()
              <<" cumulative_ideals "<<ideals<<" priced "<<priced<<" coarse "<<coarse
              <<" final "<<feasible<<std::endl;
    }
    for(Mask m:survivors)std::cout<<"mask "<<std::hex<<Word(m>>64)<<" "<<Word(m)<<std::dec<<std::endl;
}

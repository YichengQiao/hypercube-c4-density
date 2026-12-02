// Second enumerator: no transversal recursion, no maximality requirement,
// no cover DP. Find all dense masks through a fixed disjoint square partition.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using BM=std::uint32_t;
static BM b(int i){return BM{1}<<i;}
struct Direct {
    int dim, n, min, maximum=0;
    std::vector<std::pair<int,int>> edges;
    std::vector<BM> squares, blocks, legal;
    explicit Direct(int d):dim(d),min(d==4?22:0) {
        for(int k=0;k<d;++k) for(int x=0;x<(1<<d);++x) if(!(x&(1<<k)))edges.emplace_back(x,x+(1<<k));
        n=edges.size();
        for(int k=0;k<d;++k)for(int j=k+1;j<d;++j)for(int x=0;x<(1<<d);++x) {
            int diff=(1<<k)|(1<<j); if(x&diff)continue;
            BM f=0;
            for(int i=0;i<n;++i){
                auto [u,v]=edges[i];
                if((u&~diff)==x && (v&~diff)==x)f|=b(i);
            }
            squares.push_back(f);
            if(d==4 && ((k==0 && j==1)||(k==2 && j==3)))blocks.push_back(f);
        }
        if(d==3)for(BM m=0;m<b(n);++m) store(m);
        else{
            BM whole=0;
            for(auto f:blocks){if((f&whole)||std::popcount(f)!=4)std::abort();whole|=f;}
            if(blocks.size()!=8 || std::popcount(whole)!=32)std::abort();
            generate(0,0,0);
        }
        std::sort(legal.begin(),legal.end(),[](BM a,BM c){int x=std::popcount(a),y=std::popcount(c);return x==y?a<c:x>y;});
        maximum=std::popcount(legal.at(0));
    }
    void store(BM m){for(auto f:squares)if((m&f)==f)return;legal.push_back(m);}
    // Each block can supply at most three selected edges.
    void generate(unsigned block,BM m,int w){
        if(w+3*int(blocks.size()-block)<min)return;
        if(block==blocks.size()){store(m);return;}
        BM f=blocks[block];
        for(BM v=(f-1)&f;;v=(v-1)&f){generate(block+1,m|v,w+std::popcount(v));if(!v)break;}
    }
    void audit(BM h,int best){
        if(best+1-maximum<min)std::abort();
        BM active=0;
        for(int i=0;i<n;++i){auto [x,y]=edges[i];if(!(h&(b(x)|b(y))))active|=b(i);}
        std::uint64_t tested=0;
        for(unsigned i=0;i<legal.size();++i){
            BM a=legal[i];int na=std::popcount(a);
            if(2*na<=best)break;
            for(unsigned j=i;j<legal.size();++j){
                BM v=legal[j];if(na+std::popcount(v)<=best)break;
                ++tested;if(!(a&v&active))std::abort();
            }
        }
        std::cout<<h<<" "<<tested<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;int d=std::stoi(argv[1]);if(d!=3 && d!=4)return 2;Direct c(d);
    std::cerr<<c.legal.size()<<" "<<c.maximum<<"\n";
    BM h;int k;while(std::cin>>h>>k)c.audit(h,k);
}


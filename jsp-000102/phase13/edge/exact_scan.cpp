// Independent exact scan of all edge-root and vertex-root charges on a physical Q4.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using Wide = __int128_t;
using i64 = int64_t;

Wide integer(const std::string &s) {
    assert(!s.empty());
    Wide n=0;
    for (size_t k=(s[0]=='-'); k<s.size(); ++k) {
        assert(s[k]>='0' && s[k]<='9');
        n=10*n+(s[k]-'0');
    }
    return s[0]=='-' ? -n : n;
}
std::string dec(Wide v) {
    if (v<0) return "-"+dec(-v);
    if (v<10) return std::to_string(int(v));
    return dec(v/10)+char('0'+int(v%10));
}
struct Pick {
    uint16_t word[4][256]{};
    void assign(int input,int output) {
        assert(input>=0 && input<32 && output>=0 && output<16);
        for (int value=0;value<256;++value)
            if ((value>>(input%8))&1) word[input/8][value] |= uint16_t(1)<<output;
    }
    int operator()(uint32_t mask) const {
        return word[0][mask&255] | word[1][(mask>>8)&255] |
               word[2][(mask>>16)&255] | word[3][mask>>24];
    }
};
int main(int argc,char **argv) {
    assert(argc==4 || (argc==5 && std::string(argv[4])=="--profiles"));
    const bool profiles=argc==5;
    std::ifstream masks(argv[1],std::ios::binary), prices(argv[2]), config(argv[3]);
    const Wide unit=Wide(1)<<56;
    Wide payoff[4096]{},degree[5];
    bool valid[4096]{};
    std::string tok;
    for(int i=0;i<4096;++i) {
        assert(prices>>tok);
        if (tok!="x") {valid[i]=true;payoff[i]=integer(tok);}
    }
    for(auto &v:degree) {assert(config>>tok);v=integer(tok);}
    std::array<i64,1024> edge_fees{};
    std::array<i64,256> pair_fees{};
    int count;
    assert(config>>count);
    for(int row=0;row<count;++row) {
        int root,mark,first,point; i64 weight;
        assert(config>>root>>mark>>first>>point>>weight);
        assert((root==0 || root==1) && mark>0 && mark<32 && (first==0||first==1) &&
                point>0 && point<4 && weight>0 && weight<(i64(1)<<46));
        for(int word=root;word<1024;word+=2) {
            int y[3];
            for(int j=0;j<3;++j) {
                int l=(word>>(1+3*j))&7;
                int cat=std::popcount(unsigned(l&3))+3*(l>>2);
                y[j]=(mark>>cat)&1;
            }
            for(int j=0;j<3;++j) if(y[j]==first)
                edge_fees[word]+=2*weight*(4*y[(j+1)%3]-point)*(4*y[(j+2)%3]-point);
        }
    }
    assert(config>>count);
    for(int row=0;row<count;++row) {
        int root,first,z[8];i64 weight;
        assert(config>>root>>first);
        assert((root==0||root==1) && first>=0 && first<8);
        for(auto &v:z) {assert(config>>v);assert(v>=-128 && v<=128);}
        assert(config>>weight);assert(weight>0 && weight<(i64(1)<<46));
        for(int word=root;word<1024;word+=2) for(int flip=0;flip<2;++flip) {
            int l[3];
            for(int j=0;j<3;++j) {
                l[j]=(word>>(1+3*j))&7;
                if(flip) l[j]=(l[j]&4)|((l[j]&1)<<1)|((l[j]&2)>>1);
            }
            for(int j=0;j<3;++j) if(l[j]==first)
                edge_fees[word]+=2*weight*z[l[(j+1)%3]]*z[l[(j+2)%3]];
        }
    }
    const int types[]={0,1,3,4,5,6,7,12,13};
    int canonical[16]{};
    for(int w=0;w<15;++w) {
        int alt=((w&5)<<1)|((w&10)>>1);
        auto at=std::find(std::begin(types),std::end(types),std::min(w,alt));
        assert(at!=std::end(types));canonical[w]=at-types;
    }
    assert(config>>count);
    for(int row=0;row<count;++row) {
        int z[9];i64 weight;
        assert(config>>weight);assert(weight>0 && weight<(i64(1)<<46));
        for(auto &v:z) {assert(config>>v);assert(v>=-128 && v<=128);}
        for(int pair=0;pair<256;++pair) if((pair&15)!=15 && pair<240)
            pair_fees[pair]+=weight*z[canonical[pair&15]]*z[canonical[pair>>4]];
    }
    assert(!(config>>tok));
    int edge[16][16]{},directions[]={1,2,4,8},ne=0;
    std::array<std::pair<int,int>,32> ends;
    auto add=[&](int u,int v){ends[ne]={u,v};edge[v][u]=edge[u][v]=ne++;};
    for(int u=0;u<16;u+=2) add(u,u+1);
    for(int side:{1,0}) for(int j:{2,4,8}) for(int u=side;u<16;u+=2)
        if(!(u&j)) add(u,u^j);
    assert(ne==32);
    std::array<Pick,32> edge_words{};
    std::array<Pick,48> square_pairs{};
    uint32_t stars[16]{};
    for(int i=0;i<32;++i) {
        auto [u,v]=ends[i];
        stars[u]|=uint32_t(1)<<i;stars[v]|=uint32_t(1)<<i;
        auto &pick=edge_words[i];pick.assign(i,0);
        int idx=1;
        for(int j:directions) if(j!=(u^v)) {
            pick.assign(edge[u][u^j],idx++);
            pick.assign(edge[v][v^j],idx++);
            pick.assign(edge[u^j][v^j],idx++);
        }
    }
    for(int v=0;v<16;++v) for(int q=1;q<4;++q) {
        auto &pick=square_pairs[3*v+q-1];
        int rel[4]={1,directions[q],0,0},nb=2;
        for(int j:directions) if(j!=rel[0] && j!=rel[1]) rel[nb++]=j;
        for(int p=0;p<2;++p) {
            int i=rel[2*p],j=rel[2*p+1],off=4*p;
            pick.assign(edge[v][v^i],off);
            pick.assign(edge[v][v^j],off+1);
            pick.assign(edge[v^j][v^j^i],off+2);
            pick.assign(edge[v^i][v^i^j],off+3);
        }
    }
    std::array<Pick,8> facets{};
    for(int fix=0;fix<4;++fix) for(int b=0;b<2;++b) {
        std::vector<int> vertices;
        for(int v=0;v<16;++v) if(((v>>fix)&1)==b) vertices.push_back(v);
        int dst=0;
        for(int j:{1,2,4}) for(int u=0;u<8;++u) if(!(u&j))
            facets[2*fix+b].assign(edge[vertices[u]][vertices[u^j]],dst++);
    }
    Wide minima[33]{};uint32_t arg[33]{};bool seen[33]{};
    std::map<uint32_t,Wide> by_degree;
    uint32_t h=0;int n=0;
    while(masks.read(reinterpret_cast<char*>(&h),4)) {
        Wide cost=0;
        for(auto &f:facets){int w=f(h);assert(valid[w]);cost+=payoff[w];}
        uint32_t histogram=0;
        for(auto star:stars) {
            int d=std::popcount(h&star);
            cost-=degree[d];
            if(profiles) histogram+=uint32_t(1)<<(5*d);
        }
        i64 charge=0;
        for(auto &f:edge_words) charge+=edge_fees[f(h)];
        for(auto &f:square_pairs) charge+=pair_fees[f(h)];
        cost-=unit*charge;
        int e=std::popcount(h);
        if(!seen[e] || cost<minima[e]) {seen[e]=true;minima[e]=cost;arg[e]=h;}
        if(profiles) {
            auto [it,added]=by_degree.emplace(histogram,cost);
            if(!added && cost<it->second) it->second=cost;
        }
        ++n;
    }
    assert(masks.eof() && n==3212821);
    for(int e=0;e<33;++e) if(seen[e]) std::cout<<e<<" "<<dec(minima[e])<<" "<<arg[e]<<"\n";
    for(auto [h,v]:by_degree) std::cout<<"H "<<h<<" "<<dec(v)<<"\n";
}

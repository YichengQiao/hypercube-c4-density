/* Seven-hole subsets of Q6/<56>. Project four bytes directly into each physical cell. */
#include <array>
#include <bit>
#include <cassert>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <vector>
using Subset=uint32_t;
struct Cell{
    unsigned key;
    std::array<std::array<uint16_t,256>,4> image{};
    unsigned project(Subset s) const {
        return image[0][s&255]|image[1][(s>>8)&255]|image[2][(s>>16)&255]|image[3][s>>24];
    }
};
struct Row{
    int need;
    std::vector<Cell> cells;
};
std::vector<std::vector<int>> caps;
std::vector<Row> read_rows(){
    unsigned count; assert(scanf("%u",&count)==1);
    std::vector<Row> rows(count);
    for(auto& row:rows){
        unsigned nc;assert(scanf("%d%u",&row.need,&nc)==2);row.cells.resize(nc);
        for(auto& c:row.cells){
            unsigned d;assert(scanf("%u%u",&c.key,&d)==2);
            assert((size_t(1)<<d)==caps[c.key].size());
            for(unsigned i=0;i<d;i++){
                unsigned x;assert(scanf("%u",&x)==1 && x<64);
                if(x>=32)x^=56; // orbit representative, ordinary six-cube vertex x
                for(unsigned v=0;v<256;v++)
                    if(v&(1u<<(x%8)))c.image[x/8][v]|=uint16_t(1u<<i);
            }
        }
    }
    return rows;
}
int slack(Subset s,const std::vector<Row>& rows){
    int minimum=256;
    for(const auto&r:rows){
        int m=-r.need;
        for(const auto&c:r.cells)m+=caps[c.key][c.project(s)];
        if(m<0)return -1;
        minimum=std::min(minimum,m);
    }
    return minimum;
}
uint64_t lift(Subset s){
    uint64_t out=s;
    for(unsigned y=0;y<32;y++)if(s&(1u<<y))out|=uint64_t(1)<<(y^56);
    return out;
}
int main(){
    unsigned n;assert(scanf("%u",&n)==1);caps.resize(n);
    for(auto& cap:caps){
        unsigned size;assert(scanf("%u",&size)==1);cap.resize(size);
        for(int&v:cap)assert(scanf("%d",&v)==1);
    }
    auto ordinary=read_rows();
    std::vector<Subset> pool;unsigned cases=0;
    for(uint64_t q=127;q<(uint64_t(1)<<32);){
        uint64_t one=q&-q, b=q+one;
        if(slack(q,ordinary)>=0){
            pool.push_back(uint32_t(q));printf("-1 %016" PRIx64 " 0\n",lift(q));
        }
        cases++;
        q=b|(((q^b)>>2)/one);
    }
    assert(cases==3365856);
    int root;
    while(scanf("%d",&root)==1){
        auto rows=read_rows();
        for(auto s:pool){
            int gap=slack(s,rows);
            if(gap>=0)printf("%d %016" PRIx64 " %d\n",root,lift(s),gap);
        }
    }
}

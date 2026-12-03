#define main first_main
#include "../../phase63/localproof/maxima.cpp"
#undef main
#include <array>
#include <map>
#include <set>
#include <numeric>
#include <unordered_set>
struct Iso{
    std::array<M,16> verts;
    std::array<M,32> edges;
    M table[4][256]{};
    M move(M s)const{return table[0][s&255]|table[1][s>>8&255]|table[2][s>>16&255]|table[3][s>>24];}
};
int main(){
    Cube c(4);M h;int z;
    while(std::cin>>h>>z){
        M active=0;for(int i=0;i<32;++i){auto [x,y]=c.edges[i];if(!(h & (bit(x)|bit(y))))active|=bit(i);}
        std::vector<Iso> sym;
        std::array<int,4>p={0,1,2,3};
        do{for(int t=0;t<16;++t){
            Iso u;M image=0;
            for(int v=0;v<16;++v){int w=t;for(int k=0;k<4;++k)if(v>>k&1)w^=1<<p[k];
                u.verts[v]=w;if(h>>v&1)image|=bit(w);}
            if(image!=h)continue;
            for(int i=0;i<32;++i){auto [v,w]=c.edges[i];int x=u.verts[v],y=u.verts[w];if(x>y)std::swap(x,y);
                u.edges[i]=bit(std::find(c.edges.begin(),c.edges.end(),std::make_pair(x,y))-c.edges.begin());}
            for(int j=0;j<4;++j)for(int b=1;b<256;++b)u.table[j][b]=u.table[j][b&(b-1)]|u.edges[8*j+std::countr_zero((unsigned)b)];
            sym.push_back(u);
        }}while(std::next_permutation(p.begin(),p.end()));
        std::array<std::vector<M>,25> by;
        for(M m:c.maximal)by[card(m)].push_back(m);
        std::set<std::pair<M,M>> result;
        std::unordered_set<M> seen;
        for(int a=24;a*2>=z;--a){
            for(M x:by[a]){
                if(seen.count(x))continue;
                for(auto &u:sym)seen.insert(u.move(x));
                M blocked=x&active;
                for(int b=z-a;b<=a;++b){
                    // Partition the complete maximal-mask list by cardinality and enumerate
                    // every compatible pair that can attain z after deleting one copy per clash.
                    for(M y:by[b]){
                        if(card(y & ~blocked)!=z-a)continue;
                        M nonzero=x|y,doubled=x&y&~active;
                        for(auto &u:sym)result.emplace(u.move(nonzero),u.move(doubled));
                    }
                }
            }
        }
        std::cout<<h<<" "<<result.size()<<"\n";for(auto [lo,hi]:result)std::cout<<lo<<" "<<hi<<"\n";
    }
}

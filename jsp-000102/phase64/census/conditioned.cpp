#define main stage63_maximal_main
#include "../../phase63/localproof/maxima.cpp"
#undef main
#include <array>
#include <map>
#include <set>
#include <unordered_map>
using U=uint32_t;
struct Scorer{
    Cube cube{4};std::array<std::vector<U>,256> top;std::array<std::array<std::array<unsigned char,8>,256>,4> adj{};
    Scorer(){
        for(U src:cube.maximal){
            U h=0;for(unsigned i=0;i<32;i++)if(src>>i&1){auto [x,y]=cube.edges[i];int k=std::countr_zero(unsigned(x^y));
                int bit=(x&((1<<k)-1))|((x>>(k+1))<<k);h|=U(1)<<(8*k+bit);}
            U horizontal=h&0xffffff,heavy=h>>24;
            for(U keep=heavy;;keep=(keep-1)&heavy){top[255^keep].push_back(horizontal);if(!keep)break;}
        }
        for(auto&row:top){
            std::sort(row.begin(),row.end());row.erase(std::unique(row.begin(),row.end()),row.end());
            std::sort(row.begin(),row.end(),[](U x,U y){return std::popcount(x)>std::popcount(y);});
        }
        for(int k=0;k<4;k++)for(unsigned w=0;w<256;w++)for(int x=0;x<16;x++)if(std::popcount(unsigned(x))%2==0){
            unsigned bit=(x&((1<<k)-1))|((x>>(k+1))<<k);if(w>>bit&1)adj[k][w][x/2]|=1<<((x^(1<<k))/2);}
    }
    int nu(U g,int cut){
        unsigned edges[8],mates[8]{},used=0,unmatched=0;int size=0;
        for(int i=0;i<8;i++){
            edges[i]=adj[0][g&255][i]|adj[1][(g>>8)&255][i]|adj[2][(g>>16)&255][i]|adj[3][g>>24][i];
            unsigned can=edges[i]&~used;
            if(can){unsigned bit=can&-can;used|=bit;mates[std::countr_zero(bit)]=i;if(++size>=cut)return size;}
            else unmatched|=1<<i;
        }
        auto aug=[&](auto&& self,int i,unsigned &seen)->bool{
            for(unsigned u=edges[i]&~seen;u;u&=u-1){unsigned b=u&-u;if(b&seen)continue;seen|=b;unsigned j=std::countr_zero(b);
                if(!(used&b)||self(self,mates[j],seen)){used|=b;mates[j]=i;return true;}}
            return false;
        };
        for(unsigned u=unmatched;u;u&=u-1){unsigned seen=0;if(aug(aug,std::countr_zero(u),seen)&&++size>=cut)return size;}
        return size;
    }
    int value(U lower,unsigned holes){
        int best=0;U fixed=U(255^holes)<<24;
        for(U h:top[holes]){
            int pre=16+std::popcount(h),cut=pre-best;if(cut<=0)break;
            int match=nu(lower&(h|fixed),cut);if(match<cut)best=pre-match;
        }
        return best;
    }
};
#ifndef Q8_OPTIMAL_TABLE
int main(){Scorer score;U lower;while(std::cin>>lower){std::cout<<lower;
    for(int h=0;h<256;h++)std::cout<<" "<<score.value(lower,h);std::cout<<"\n";
}}
#endif

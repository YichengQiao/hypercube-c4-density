// Independent five-cube roots from the full inclusion-maximal Q4 catalogue.
#define main unused_four_program
#include "../../phase63/localproof/maxima.cpp"
#undef main
#include <array>
#include <map>
#include <set>
#include <unordered_set>
using Big=unsigned __int128;using U=std::uint64_t;
int adr(int x,int k){return (x&((1<<k)-1))|((x>>(k+1))<<k);}
int expd(int x,int k){return (x&((1<<k)-1))|((x>>k)<<(k+1));}
struct FiveBuild{
 std::unordered_set<M> large;
 std::vector<M> orbits;std::vector<std::array<std::array<M,256>,4>> transforms;
 std::map<std::array<int,4>,std::vector<M>> labels;
 FiveBuild(){
    Cube four(4);
    for(M w:four.maximal){
        M g=0;
        for(M v=w;v;v&=v-1){auto[x,y]=four.edges[std::countr_zero(v)];int k=std::countr_zero((unsigned)(x^y));
            g|=M(1)<<(8*k+adr(x,k));}
        if(card(g)<20)continue;
        // Every large admissible graph is contained in a maximal graph.
        auto sub=[&](auto&& self,M q,M pool)->void{
            large.insert(q);if(card(q)==20)return;
            while(pool){M b=pool&-pool;pool^=b;self(self,q^b,pool);}
        };sub(sub,g,g);
    }
    std::array<int,4>p={0,1,2,3};
    do {for(int shift=0;shift<16;shift++){
        int mv[16]={};for(int x=1;x<16;x++)mv[x]=mv[x&(x-1)]|(1<<p[std::countr_zero(unsigned(x))]);
        std::array<std::array<M,256>,4> t;
        for(int k=0;k<4;k++){t[k][0]=0;for(int b=1;b<256;b++){
            int x=expd(std::countr_zero(unsigned(b)),k);
            t[k][b]=t[k][b&(b-1)]|(M(1)<<(8*p[k]+adr(shift^mv[x],p[k])));
        }}
        transforms.push_back(t);
    }}while(std::next_permutation(p.begin(),p.end()));
    for(M w:large)if(card(w)>=22){std::array<int,4>d{};for(int k=0;k<4;k++)d[k]=std::popcount((unsigned char)(w>>(8*k)));labels[d].push_back(w);}
    while(!large.empty()){
        M w=*large.begin(),rep=~M(0);
        for(auto &t:transforms){M v=0;for(int k=0;k<4;k++)v|=t[k][(w>>(8*k))&255];rep=std::min(rep,v);large.erase(v);}
        orbits.push_back(rep);
    }
 }
 void output(int n,M a,M b,M cross){
    Big g=Big(cross)<<64;for(int k=0;k<4;k++)g|=Big(((a>>(8*k))&255)|(((b>>(8*k))&255)<<8))<<(16*k);
    std::cout<<n<<" "<<U(g)<<" "<<U(g>>64)<<"\n";
 }
 void visit(M a,M b,int maxj){
    int h=card(a)+card(b);
    unsigned nb[16]{};
    for(M w=a&b;w;w&=w-1){int e=std::countr_zero(w),k=e/8,x=expd(e%8,k),y=x^(1<<k);nb[x]|=1<<y;nb[y]|=1<<x;}
    // Enumerate maximal-independent candidates by taking an independent even shore,
    // then using every possible compatible odd subset of the exact size.
    unsigned even[8],odd[8];int z=0,o=0;
    for(int x=0;x<16;x++)if(std::popcount(unsigned(x))%2)odd[o++]=x;else even[z++]=x;
    unsigned X[256]{},blocked[256]{},O=0;for(int x:odd)O|=1u<<x;
    for(int s=0;s<256;s++){
        if(s){int j=std::countr_zero(unsigned(s));X[s]=X[s&(s-1)]|(1u<<even[j]);blocked[s]=blocked[s&(s-1)]|nb[even[j]];}
        int take=std::popcount(unsigned(s)),room=std::min(56-h,maxj)-take;
        unsigned avail=O&~blocked[s];
        if(take+std::popcount(avail)<54-h||room<0)continue;
        for(unsigned v=avail;;v=(v-1)&avail){
            int j=take+std::popcount(v);if(j<=maxj&&54<=h+j&&h+j<=56)output(h+j,a,b,v|X[s]);
            if(v==0)break;
        }
    }
 }
 void run(){
    for(M a:orbits)for(auto& [d,group]:labels){
        int hi=16,total=card(a);for(int k=0;k<4;k++){hi=std::min(hi,d[k]+std::popcount((unsigned char)(a>>(8*k))));total+=d[k];}
        if(total<2*card(a)||hi+total<54||total<44)continue;
        for(M b:group)visit(a,b,hi);
    }
 }
};
int main(){FiveBuild tree;tree.run();}

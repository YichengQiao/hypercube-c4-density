// A six-cube is two physical five-cubes and a cross set disjoint from a vertex cover.
// Inputs are the separately reconstructed small cube roots and the fixed high-five reference.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using W=unsigned __int128;using U=std::uint64_t;
unsigned spread(unsigned v,unsigned mask){
#ifdef __BMI2__
    return _pdep_u32(v,mask);
#else
    unsigned r=0;while(mask){unsigned b=mask&-mask;mask^=b;if(v&1)r|=b;v>>=1;}return r;
#endif
}
using H=unsigned short;using V=std::uint32_t;using Sig=std::array<H,5>;
struct Board {
    W w; Sig bits,dirs;
    Board(W x):w(x){for(int k=0;k<5;++k){bits[k]=H(x>>(16*k));dirs[k]=std::popcount(bits[k]);}}
};
struct Join {
    V bases[5]{},nbr[32]{};std::uint64_t boards[2]{},outputs[2]{}; W lower,upper;int k,hi;
    Join(){for(int j=0;j<5;j++)for(int x=0;x<32;x++)if(!(x>>j&1))bases[j]|=V(1)<<x;}
    void emit(V removed){
        int missing=std::popcount(removed);int t=k-missing;
        if(t<0||t>1||t>hi)std::abort();
        ++outputs[t];std::cout<<131+t<<" "<<U(lower)<<" "<<U(lower>>64)<<" "<<U(upper)<<" "<<U(upper>>64)<<" "<<~removed<<"\n";
    }
    void complete(V rem,V used,int n){
        if(n==0){emit(used);return;}
        while(std::popcount(rem)>=n){
            V b=rem&-rem;rem^=b;complete(rem,used|b,n-1);
        }
    }
    void cover(V free,V used,int spent){
        if(spent>k)return;
        // On the residual graph, branch on a maximum-degree vertex: choose it,
        // or leave it uncovered and take every residual neighbour.
        int at=-1,deg=0;V pack=0;
        for(V r=free;r;r&=r-1){
            int x=std::countr_zero(r);V n=free&nbr[x];
            if(!n)continue;
            int d=std::popcount(n);if(d>deg){deg=d;at=x;}
            if(!(pack>>(x)&1)&&(n&~pack)){V b=(n&~pack)&-(n&~pack);pack|=b|(V(1)<<x);}
        }
        if(spent+std::popcount(pack)/2>k)return;
        if(at<0){for(int t=0;t<=hi;t++)if(k-t>=spent)complete(free,used,k-t-spent);return;}
        V b=V(1)<<at,n=free&nbr[at];cover(free^b,used|b,spent+1);
        cover(free&~(b|n),used|n,spent+std::popcount(n));
    }
    void test(const Board&a,const Board&b,int need,int top){
        ++boards[0];if(top)++boards[1];k=32-need;hi=top;
        Sig common;V matched=0;
        for(int j=0;j<5;j++){
            common[j]=a.bits[j]&b.bits[j];
            V v=spread(common[j],bases[j]);V pair=v&~matched&~(matched>>(1<<j));
            matched|=pair|(pair<<(1<<j));
        }
        if(std::popcount(matched)>2*k)return;
        // Reverse direction order for a second independent matching lower bound.
        matched=0;
        for(int j=4;j>=0;j--){V v=spread(common[j],bases[j]);
            V pair=v&~matched&~(matched>>(1<<j));matched|=pair|(pair<<(1<<j));}
        if(std::popcount(matched)>2*k)return;
        // Improve the partial matching to maximum cardinality before enumerating covers.
        std::fill(nbr,nbr+32,0);
        for(int j=0;j<5;j++)for(V a=spread(common[j],bases[j]);a;a&=a-1){
            int x=std::countr_zero(a),y=x^(1<<j);nbr[x]|=V(1)<<y;nbr[y]|=V(1)<<x;
        }
        int mate[32];std::fill(mate,mate+32,-1);int size=0;
        auto aug=[&](auto&& self,int x,V& seen)->bool{
            for(V yy=nbr[x]&~seen;yy;yy&=yy-1){int y=std::countr_zero(yy);V by=V(1)<<y;if(seen&by)continue;seen|=by;
                if(mate[y]<0||self(self,mate[y],seen)){mate[y]=x;return true;}}
            return false;
        };
        for(int x=0;x<32;x++)if(std::popcount(unsigned(x))%2==0){V seen=0;if(aug(aug,x,seen)&&++size>k)return;}
        lower=a.w;upper=b.w;cover(~V(0),0,0);
    }
};
int main(){
    std::vector<Board> roots[57];std::set<W> dense[57];int e;U lo,hi;
    int n;std::cin>>n;for(int i=0;i<n;i++){std::cin>>e>>lo>>hi;W w=(W(hi)<<64)|lo;
        if(e==54)roots[54].emplace_back(w);else dense[e].insert(w);}
    std::vector<std::array<std::array<W,256>,10>> perm;
    std::array<int,5> pi={0,1,2,3,4};
    do {for(int shift=0;shift<32;shift++){
        int v[32]={};for(int x=1;x<32;x++)v[x]=v[x&(x-1)]|(1<<pi[std::countr_zero(unsigned(x))]);
        std::array<std::array<W,256>,10> tbl{};
        for(int j=0;j<10;j++)for(int s=1;s<256;s++){
            int edge=8*j+std::countr_zero(unsigned(s));int ax=edge/16,pos=edge%16;
            int m=(1<<ax)-1;int x=(pos&m)|((pos&~m)<<1);int mv=shift^v[x],dst=pi[ax];
            int dm=(1<<dst)-1;int sub=(mv&dm)|((mv>>(dst+1))<<dst);
            tbl[j][s]=tbl[j][s&(s-1)]|(W(1)<<(16*dst+sub));
        }
        perm.push_back(tbl);
    }}while(std::next_permutation(pi.begin(),pi.end()));
    auto move=[](W w,const auto& t){W out=0;for(int j=0;j<10;j++,w>>=8)out|=t[j][(unsigned char)w];return out;};
    std::set<W> generated[57];for(int k=55;k<=56;k++)for(W w:dense[k]){
        W low=~W(0);for(const auto& t:perm)low=std::min(low,move(w,t));generated[k].insert(low);
    }
    std::map<Sig,std::vector<Board>> bank[57];int s;
    while(std::cin>>e>>lo>>hi>>s){W w=(W(hi)<<64)|lo;roots[e].emplace_back(w);std::set<W> seen;
        for(const auto& p:perm)seen.insert(move(w,p));
        if((int)seen.size()!=s||!generated[e].erase(*seen.begin()))std::abort();
        for(W q:seen){Board b(q);bank[e][b.dirs].push_back(b);}
    }
    if(!generated[55].empty()||!generated[56].empty())std::abort();
    perm.clear();perm.shrink_to_fit();Join solver;
    for(int a=54;a<=56;a++)for(int b=a;b<=56;b++){
        int v=131-a-b;if(v>21||b<55)continue;
        for(const auto& x:roots[a])for(const auto& [d,set]:bank[b]){
            int m=32;for(int k=0;k<5;k++)m=std::min(m,(int)x.dirs[k]+d[k]);if(v>m)continue;
            int j=v+1<=m;for(const auto& y:set)solver.test(x,y,v,j);
        }
    }
    std::cerr<<solver.boards[0]<<" "<<solver.boards[1]<<" "<<solver.outputs[0]<<" "<<solver.outputs[1]<<"\n";
}


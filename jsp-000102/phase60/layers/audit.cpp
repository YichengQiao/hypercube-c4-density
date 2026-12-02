// Independent scan. Move the 304-edge layer, keep the 299-edge layers fixed, and
// build physical neighbor lists for any placement not certified by a greedy matching.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using Layer=array<U,7>;
constexpr U low[6]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
U swap_bits(U word,int d){
 if(d==6)return word;
 const int delta=1<<d;const U m=low[d];
 return ((word&m)<<delta)|((word>>delta)&m);
}
int direction(int x,int y){ int diff=x^y;return diff?countr_zero(unsigned(diff)):6; }
struct Graph{
 array<U,64> a{},frozen{};
 Graph(const Layer& common){
    for(int d=0;d<7;d++)for(U b=common[d];b;b&=b-1){
        int x=countr_zero(b);int y=x^((1<<d)&63);a[x]|=U(1)<<y;
    }
 }
 bool grow(int x,U& seen,array<int,64>& mate){
    for(U b=a[x]&~seen;b;b&=b-1){
        U e=b&-b;if(seen&e)continue;seen|=e;int y=countr_zero(b);
        if(mate[y]<0 || grow(mate[y],seen,mate)){mate[y]=x;return true;}
    }
    return false;
 }
 int size(int cutoff,array<int,64>& mate){
    U rights=~U(0),to_try=0;mate.fill(-1);
    for(int x=0;x<64;x++){
        auto options=a[x]&rights;
        if(!options){to_try|=U(1)<<x;continue;}
        int y=countr_zero(options);mate[y]=x;rights^=U(1)<<y;
    }
    int m=64-popcount(rights);
    for(;m<cutoff && to_try;to_try&=to_try-1){
        U seen=0;m+=grow(countr_zero(to_try),seen,mate);
    }
    return m;
 }
 long long nodes=0;
 bool safe(array<int,7>& quotas,int rem){
    ++nodes;array<int,64> mate;
    int m=size(52+rem,mate);if(m>=52+rem)return true;
    if(m<=51)return false;
    vector<pair<int,U>> locks;
    for(int y=0;y<64;y++){
        int x=mate[y];if(x<0)continue;int d=direction(x,y);U e=U(1)<<y;
        if(!quotas[d] || (frozen[x]&e))continue;
        a[x]^=e;quotas[d]--;
        if(!safe(quotas,rem-1))return false;
        a[x]^=e;quotas[d]++;
        // Later children keep this matching edge. Each final deletion family
        // enters exactly the child for its first deleted, still-available edge.
        frozen[x]|=e;locks.emplace_back(x,e);
    }
    for(auto [x,e]:locks)frozen[x]^=e;
    return true;
 }
};
int main(){
 int n;cin>>n;Layer m;for(auto& h:m)cin>>h;
 vector<Layer> fixed(n);for(auto& a:fixed)for(auto& h:a)cin>>h;
 array<int,7> p{0,1,2,3,4,5,6};
 long long cnt=0,nA=0,nH=0,low=0,critical=0,nodes=0,scalar=0;
 do{
    array<Layer,2> init{};array<int,7> ms{};
    for(int d=0;d<7;d++){
        for(U s=m[d];s;s&=s-1){
            int q=countr_zero(s),x=q|((popcount(unsigned(q))&1)<<6),t=0;
            for(int i=0;i<7;i++)if(x&(1<<i))t|=1<<p[i];
            init[0][p[d]]|=U(1)<<(t&63);
        }
        ms[p[d]]=popcount(m[d]);
        init[1][p[d]]=swap_bits(init[0][p[d]],p[d]);
    }
    vector<array<int,7>> defect(n);
    vector<int> maxheavy(n,0);
    for(int k=0;k<n;k++){
        auto& q=defect[k];
        for(int i=0;i<7;i++)q[i]=ms[i]+popcount(fixed[k][i])-85;
        if(*min_element(q.begin(),q.end())>=0)
            for(int i=0;i<7;i++)if(q[i]>=3)maxheavy[k]|=1<<i;
    }
    for(int t=0;t<64;t++){
        if(t)for(auto& a:init)for(auto& x:a)x=swap_bits(x,countr_zero(unsigned(t)));
        for(auto &moving:init)for(int k=0;k<n;k++){
            cnt++;int flags=maxheavy[k], cutoff=flags?57:53;
            nA+=bool(flags);nH+=popcount(unsigned(flags));
            Layer common;U usedL=0,usedR=0;
            for(int z=0;z<7;z++){
                int d=(3*z+2)%7;common[d]=moving[d]&fixed[k][d];
                auto use=common[d]&~usedL&~swap_bits(usedR,d);
                usedL|=use;usedR|=swap_bits(use,d);
            }
            if(popcount(usedR)>=cutoff)continue;
            // A different directional greedy matching often suffices.
            usedL=usedR=0;
            for(int z=0;z<7;z++){
                int d=(5*z+1)%7;
                U use=common[d]&~usedL&~swap_bits(usedR,d);
                usedL|=use;usedR|=swap_bits(use,d);
            }
            if(popcount(usedR)>=cutoff)continue;
            scalar++;Graph g(common);array<int,64> mate;
            int nu=g.size(cutoff,mate);assert(nu>=53);
            if(!flags || nu>=57)continue;
            low++;
            for(int d=0;d<7;d++)if(flags>>d&1){
                auto q=defect[k];q[d]-=3;assert(accumulate(q.begin(),q.end(),0)==5);
                critical++;assert(g.safe(q,5));
            }
            nodes+=g.nodes;
        }
    }
 }while(next_permutation(p.begin(),p.end()));
 cout<<cnt<<' '<<nA<<' '<<nH<<' '<<low<<' '<<critical<<' '<<nodes<<' '<<scalar<<'\n';
}

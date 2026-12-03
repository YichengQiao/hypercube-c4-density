#define HELPER_ONLY
#include "match.cpp"
#include "joint.h"
#include "forced.hpp"
int addr(unsigned x){return (x>>1)+32*(popcount(x)%2);}
int main(){
 vector<pair<int,int>>e;
 for(int d=0;d<3;d++)for(int i=0;i<8;i++)if(!(i>>d&1))e.emplace_back(i,i+(1<<d));
 for(int g=0;g<4096;g++)for(int mask:{255,183,((g*19)%256)}){
    W allow=0;
    for(int x=0;x<8;x++)if(mask>>x&1)allow|=1ull<<addr(x);
    G f={};for(int i=0;i<12;i++)if(g>>i&1){
       auto [x,y]=e[i];int k=popcount((U)x)%2?y:x;
       if((mask>>x)&(mask>>y)&1)f[i/4]|=1u<<(k>>1);
    }
    auto valid=[&](int x){for(int i=0;i<12;i++)if((x>>e[i].first)&(x>>e[i].second)&(g>>i)&1)return false;return true;};
    int opt=0;
    for(int x=mask;x;x=(x-1)&mask)if(valid(x))opt=max(opt,popcount((U)x));
    assert(matching(f,f,32)+opt==popcount((U)mask));
    W out=Link(f,f).choose(allow);assert(!(out&~allow)&&popcount(out)==opt);
    int bits=0;for(int x=0;x<8;x++)if(out>>addr(x)&1)bits|=1<<x;
    assert(valid(bits));
    auto p=Solver(f,f).evaluate(allow);
    assert(p.n==opt);
    W all=allow;
    for(int j=0;j<=255;j++)if(!(j&~mask)&&valid(j)){
       W y=0;for(int x=0;x<8;x++)if(j>>x&1)y|=1ull<<addr(x);
       int loss=opt-popcount(y);
       assert(popcount(p.unpaired&~y)<=loss);
       if(!loss)all&=y;
    }
    assert(all==p.must);
 }
 cout<<"12288 tests passed"<<endl;
}



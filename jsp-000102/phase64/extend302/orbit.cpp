#include "../layers/matching.hpp"
#include <set>
#include <map>
using Spectrum=array<int,7>;
Bank star[128];set<Bank> valid;
long long tested=0;
const Spectrum sorted_quota{39,39,39,43,43,43,50};
void gen(Bank& b,int k,int start){
    ++tested;Spectrum cnt;int e=0;for(int d=0;d<7;d++){cnt[d]=popcount(b[d]);e+=cnt[d];}
    if(e>=297){sort(cnt.begin(),cnt.end());if(equal(cnt.begin(),cnt.end(),sorted_quota.begin(),[](int x,int y){return x>=y;}))valid.insert(b);}
    if(k==4)return;
    for(int v=start;v<128;v++){for(int d=0;d<7;d++)b[d]^=star[v][d];gen(b,k+1,v+1);for(int d=0;d<7;d++)b[d]^=star[v][d];}
}
int main(){
    for(int x=0;x<128;x++)for(int d=0;d<7;d++){int y=(popcount((unsigned)x)&1)?(x^(1<<d)):x;star[x][d]=U(1)<<(y&63);}
    int n;cin>>n;while(n--){Bank b;for(auto& v:b)cin>>v;gen(b,0,0);}
    cout<<tested<<' '<<valid.size()<<'\n';for(auto& b:valid){for(auto v:b)cout<<v<<' ';cout<<'\n';}
}

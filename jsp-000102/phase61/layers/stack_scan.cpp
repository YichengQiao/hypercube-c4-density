#include "match.hpp"
Bank transform(const Bank& g,const array<int,7>& p,const array<int,64>& vertex,int t){
    Bank out{};
    for(int d=0;d<7;d++){
        int reflected=popcount(unsigned(t))%2?(1<<p[d])&63:0;
        for(U b=g[d];b;b&=b-1)out[p[d]]|=U(1)<<(vertex[countr_zero(b)]^(t&63)^reflected);
    }
    return out;
}
int main(){
 int n;cin>>n;vector<vector<Bank>> classes(n);
 for(auto& v:classes){int k;cin>>k;v.resize(k);for(auto& g:v)for(auto& m:g)cin>>m;}
 int count;cin>>count;
 while(count--){
    int i,j,old,t;array<int,7> p;
    cin>>i>>j>>old>>t;for(auto& d:p)cin>>d;
    array<int,64> map{};
    for(int q=0;q<64;q++){
        int x=q|((popcount(unsigned(q))%2)<<6);
        for(int a=0;a<7;a++)if(x>>a&1)map[q]|=(1<<p[a])&63;
    }
    int best=65,ia=-1,ib=-1,rev=-1;
    for(int b=0;b<(int)classes[j].size();b++){
        Bank both[2];both[0]=transform(classes[j][b],p,map,t);
        for(int d=0;d<7;d++)both[1][d]=movebit(both[0][d],d);
        for(int a=0;a<(int)classes[i].size();a++)for(int z=0;z<2;z++){
            int v=matching(classes[i][a],both[z],best);
            if(v<best){best=v;ia=a;ib=b;rev=z;}
        }
    }
    assert(best<=old);
    cout<<i<<' '<<j<<' '<<best<<' '<<ia<<' '<<ib<<' '<<rev<<'\n';
 }
}

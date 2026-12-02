#include "match.hpp"
#include <map>
using Perm=array<int,7>;
using Action=array<int,64>;
Action bits(Perm p){
 Action a{};
 for(int u=0;u<64;u++){
    int x=u|((popcount(unsigned(u))&1)<<6);
    for(int i=0;i<7;i++)if(x>>i&1)a[u]|=(1<<p[i])&63;
 }
 return a;
}
Bank apply_map(const Bank& g,Perm p,const Action& a){
 Bank out{};
 for(int d=0;d<7;d++)for(U b=g[d];b;b&=b-1)out[p[d]]|=U(1)<<a[countr_zero(b)];
 return out;
}
struct Representative {Bank b;int index,e,shift;Perm p;};
int main(){
 int n;cin>>n;vector<Representative> all;map<Bank,int> ids;
 for(int k=0;k<n;k++){
    int e;cin>>e;Bank w;array<int,7> role{};for(int& v:role)cin>>v;for(U& b:w)cin>>b;
    // The original role code is 0 for a (128,129) normal, 1 for a (128,128) normal, 2 for heavy.
    Bank smallest;smallest.fill(~U(0));Perm bestp{},p{0,1,2,3,4,5,6};int bestt=-1;
    do{
        bool ok=true;for(int d=0;d<7;d++)if(p[d]/3!=role[d])ok=false;
        if(!ok)continue;
        Bank current=apply_map(w,p,bits(p)),other;
        for(int d=0;d<7;d++)other[d]=movebit(current[d],d);
        for(unsigned s=0;s<64;s++){
            if(s){int d=countr_zero(s);for(auto* a:{&current,&other})for(U& x:*a)x=movebit(x,d);}
            unsigned g=s^(s>>1);
            for(int par=0;par<2;par++){
                const auto& a=par?other:current;
                if(a<smallest){smallest=a;bestp=p;bestt=g|((par^(popcount(g)&1))<<6);}
            }
        }
    }while(next_permutation(p.begin(),p.end()));
    assert(bestt>=0);
    auto [it,fresh]=ids.emplace(smallest,all.size());
    if(fresh){
        all.push_back({smallest,k,e,bestt,bestp});cout<<"C "<<e<<' '<<k<<' '<<bestt;for(int v:bestp)cout<<' '<<v;cout<<'\n';
    }
    cout<<"I "<<it->second<<'\n';
 }
 Perm p{0,1,2,3,4,5,6};
 struct Act {Perm p;Action a;};
 vector<Act> actions;
 do{
    if(p[6]!=6)continue;
    if(any_of(p.begin(),p.begin()+3,[](int j){return j<3;}))continue;
    actions.push_back({p,bits(p)});
 }while(next_permutation(p.begin(),p.end()));
 assert(actions.size()==36);
 // Reuse the orbit of the second layer for every compatible first graph.
 struct Pos{int value=65,t=0;Perm p{};};
 vector<vector<Pos>> values(all.size(),vector<Pos>(all.size()));
 for(size_t j=0;j<all.size();j++)for(auto &a:actions){
    auto w=apply_map(all[j].b,a.p,a.a);Bank other;
    for(int d=0;d<7;d++)other[d]=movebit(w[d],d);
    for(unsigned z=0;z<64;z++){
        if(z){int d=countr_zero(z);for(auto* u:{&w,&other})for(auto& b:*u)b=movebit(b,d);}
        unsigned gray=z^(z>>1);
        for(size_t i=0;i<all.size();i++){
            if(all[i].e+all[j].e!=598 || all[i].e>all[j].e || (all[i].e==all[j].e&&i>j))continue;
            for(int par=0;par<2;par++){
                auto& rec=values[i][j];
                int m=matching(all[i].b,par?other:w,rec.value);
                if(m<rec.value)rec={m,int(gray|((par^(popcount(gray)&1))<<6)),a.p};
            }
        }
    }
 }
 for(size_t i=0;i<all.size();i++)for(size_t j=0;j<all.size();j++){
    auto& r=values[i][j];if(r.value==65)continue;
    cout<<"P "<<i<<' '<<j<<' '<<r.value<<' '<<r.t;for(int v:r.p)cout<<' '<<v;cout<<'\n';
 }
}

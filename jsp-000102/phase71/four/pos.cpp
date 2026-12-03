#define COARSE_ONLY
#include "coarse.cpp"
using Bank=array<M,6>;
Bank make(G a,G b,M h){
 Bank x;for(int i=0;i<5;i++)x[i]=(M(a[i])|(M(b[i])<<16));x[5]=h;return x;
}
int score(Bank x,Bank y){
 G6 g;
 for(int d=0;d<=5;d++)for(M m=x[d]&y[d];m;m&=m-1){int i=ins(countr_zero(m),d);g.add(i,i^(1<<d));}
 return g.match();
}
int main(){
  int n;cin>>n;map<pair<M,V>,vector<pair<int,Bank>>> lookup;
  while(n--){
    int i,j;M d,h;G x,y;V q;cin>>i>>j>>d>>h;
    for(auto&b:q)cin>>b;for(auto &b:x)cin>>b;for(auto&b:y)cin>>b;
    if(size5(x)+size5(y)!=106)continue;
    lookup[{d,q}].push_back({i,make(x,y,~h)});
  }
  V p={0,1,2,3,4};do{for(int t=0;t<32;t++)K.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()));
  int ref;long called=0,live=0;
  while(cin>>ref){
    array<G,4>g;for(auto&v:g)for(auto&x:v)cin>>x;M holes,block,a,b;cin>>holes>>block>>a>>b;
    M c,d;int z;cin>>c>>d>>z;
    V q;for(int i=0;i<5;i++){q[i]=85;for(auto&u:g)q[i]-=popcount(u[i]);}
    vector<M>as;Edges A(g[0],g[1]);
    choose(A,c|~block,13,0,[&](M v){as.push_back(v);});
    int lim=size5(g[0])+size5(g[1])+z-94;
    for(int t=0;t<3840;t++){
     auto&m=K[t];V r;for(int i=0;i<5;i++)r[m.p[i]]=q[i];
     auto it=lookup.find({translate(m,d),r});if(it==lookup.end())continue;
     G x=m.move(g[0]),y=m.move(g[1]);
     M u=~0u;vector<M>ms;for(auto a:as){M v=translate(m,a);u&=v;ms.push_back(v);}
     for(int sw=0;sw<2;sw++,swap(x,y)){
        auto aa=make(x,y,u);
        for(auto &[i,b]:it->second){
          called++;if(score(aa,b)>lim)continue;
          bool feasible=false;for(M v:ms)if(score(make(x,y,v),b)<=lim){feasible=true;break;}
          if(feasible){live++;cout<<ref<<" "<<i<<" "<<t<<" "<<sw<<endl;}
        }
     }
    }
  }
  cerr<<called<<" "<<live<<endl;
}

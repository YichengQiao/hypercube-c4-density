#define COARSE_ONLY
#include "coarse.cpp"
int main(){
 int n;cin>>n;
 vector<array<G,2>>D(n);for(auto&q:D)for(auto&r:q)for(auto&x:r)cin>>x;
 map<int,vector<pair<array<G,2>,M>>> bset;
 int nr;cin>>nr;
 while(nr--){int id;M u,v;array<G,2>B;
 cin>>id>>u>>v;for(auto&r:B)for(auto&x:r)cin>>x;
 Edges E(B[0],B[1]);choose(E,~0u,24,0,[&](M h){bset[id].push_back({B,h});});
 }
 V p={0,1,2,3,4};vector<iso>ops;do{for(int i=0;i<32;i++)ops.emplace_back(p,i);}while(next_permutation(p.begin(),p.end()));
 M base=~((1u<<0)|(1u<<15)|(1u<<22)|(1u<<25));long tests=0,ok=0;
 int k,idx,id,t,sw,j;
 while(cin>>k>>idx>>id>>t>>sw>>j){
   if(!bset.count(id))continue;
   for(auto&[B,u]:bset[id]){
     auto&m=ops[t];G6 g;
     for(M v=translate(m,u)&base;v;v&=v-1){int x=countr_zero(v);g.add(x,x+32);}
     for(int z=0;z<2;z++){
        G h=m.move(B[z^sw]);for(int d=0;d<5;d++)for(M v=h[d]&D[j][z][d];v;v&=v-1){
            int x=ins(countr_zero(v),d)+32*z;g.add(x,x^(1<<d));}
     }
     tests++;if(g.match()<=24){ok++;cout<<k<<" "<<idx<<" "<<id<<" "<<t<<" "<<sw<<" "<<j<<" "<<u<<"\n";}
   }
 }
 cerr<<tests<<" "<<ok<<endl;
}

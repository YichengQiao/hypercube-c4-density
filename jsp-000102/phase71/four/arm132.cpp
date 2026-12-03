#include "full.cpp"
struct Re{array<G,4>g;M m,mask,u,v;int id;};
int main(){
  vector<Re>cor;
  int n;cin>>n;unordered_map<G,set<pair<G,M>>,hashg>idx;
  for(int a=0;a<n;a++){
    Re r;cin>>r.id;for(auto&v:r.g)for(auto&x:v)cin>>x;
    cin>>r.m>>r.mask>>r.u>>r.v;
    if(popcount(r.u)+popcount(r.v)!=45)continue;
    cor.push_back(r);idx[r.g[0]];idx[r.g[1]];
  }
  read(4);
  for(auto&m:K)for(auto&a:P){
    if(size5(a.g[0])<54)continue;
    auto it=idx.find(m.move(a.g[0]));if(it!=idx.end())it->second.insert({m.move(a.g[1]),~translate(m,a.holes)});
  }
  long pairs=0,good=0,match=0;
  for(auto&r:cor){
     V b;for(int d=0;d<5;d++){
       b[d]=65;for(auto&g:r.g)b[d]-=popcount(g[d]);}
     for(auto&[x,u]:idx[r.g[0]])for(auto&[y,v]:idx[r.g[1]]){
       pairs++;
       bool ok=true;for(int d=0;d<5;d++)if(popcount(x[d])+popcount(y[d])!=b[d])ok=false;
       if(!ok)continue;good++;
       if(!Edges(x,y).enough(~0u,24))continue;
       match++;
       Edges bf(x,y),cf(r.g[2],r.g[3]),af(r.g[0],r.g[1]);
       bool viable=false;
       choose(bf,~0u,24,0,[&](M bh){
         auto test=[&](M ch){if(af.enough(~((u&v&bh)|(r.mask&ch)),13))viable=true;};
         if(r.m)test(~r.m);else choose(cf,~0u,23,0,test);
       });
       if(!viable)continue;
       cout<<r.id<<" "<<u<<" "<<v;
       for(auto g:{x,y})for(auto z:g)cout<<" "<<z;cout<<"\n";
     }
  }
  cerr<<pairs<<" "<<good<<" "<<match<<endl;
}

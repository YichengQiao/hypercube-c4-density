#define main index_main
#include "index.cpp"
#undef main
using Chart=pair<G,V>;
map<Chart,vector<Move>> av;
vector<Move>& aframe(G g,V q){
    for(int i=0;i<5;i++)g[i]&=0xffff0000u;
    g[5]=0;
    Chart y={g,q};if(av.contains(y))return av[y];
    V p{0,1,2,3,4,5};
    do{
      for(int t=0;t<32;t++){
        auto k=mk(p,t);
        Chart dest{push(g,k),transport(q,k.first)};
        V inv;for(int a=0;a<6;a++)inv[k.first[a]]=a;
        av[dest].push_back(mk(inv,k.second[0]));
      }
    }while(next_permutation(p.begin(),p.begin()+5));
    return av.at(y);
}
int main(int argc,char**argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  W h;G a,b,q;int id=-1;set<tuple<W,G,G>>seen;map<Chart,int> tags;
  while(cin>>h){
    id++;for(G*p:{&a,&b,&q})for(auto&z:*p)cin>>z;
    tuple<W,G,G> key{~0ull,a,b};
    for(auto&k:frame(h)){
       G c=push(a,k),d=push(b,k);if(c>d)swap(c,d);
       key=min(key,make_tuple(image(h,k),c,d));
    }
    if(!seen.insert(key).second)continue;
    for(int side=0;side<2;side++){
      auto s=side?b:a;auto &moves=aframe(s,argc==1?q:V{});
      G best;best.fill(~0u);Move m;
      for(auto&k:moves){
         G z=push(s,k);
         if(z<best){best=z;m=k;}
      }
      G c=best;for(int i=0;i<5;i++)c[i]&=0xffff0000u;c[5]=0;
      Chart u{c,argc==1?transport(q,m.first):V{}};
      if(!tags.contains(u))tags[u]=tags.size();
      cout<<tags[u]<<" "<<id<<" "<<side;show(best);show(transport(q,m.first));show(m.first);cout<<" "<<m.second[0]<<"\n";
    }
  }
  cerr<<tags.size()<<"\n";
}

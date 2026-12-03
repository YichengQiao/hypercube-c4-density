#define main ignore_main
#include "index.cpp"
#undef main
struct A{G x;V q;int id,side,anchor;V perm; int offset;};
int sizeg(G g){int e=0;for(int i=0;i<6;i++)e+=popcount(g[i]);return e;}
G meet(G a,G b){for(int i=0;i<6;i++)a[i]&=b[i];return a;}
struct Bin {G core;int anchor;vector<int>ix;};
int main(int argc,char**argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  vector<A>a;A r;
  while(cin>>r.anchor>>r.id>>r.side){
     for(G*g:{&r.x,&r.q,&r.perm})for(auto&v:*g)cin>>v;
     cin>>r.offset;a.push_back(r);
  }
  if(argc<2){
    map<G,G>cache;set<G>lo;set<pair<G,int>>c;
    for(auto&r:a){
      G u=r.x;for(int i=0;i<5;i++)u[i]&=65535;u[5]=0;
      if(!cache.count(u)){Move m;cache[u]=canon(u,V{},m,true).first;}
      lo.insert(cache[u]);c.insert({cache[u],r.anchor});
    }
    cerr<<lo.size()<<" "<<c.size()<<"\n";
  }
  for(int th:{90,95,100,105,110}){
    if(argc>=2 && th!=atoi(argv[1]))continue;
    vector<Bin>b;
    map<int,vector<int>>ids;
    for(int i=0;i<int(a.size());i++){
      auto&r=a[i];int best=-1,score=INT_MIN;auto&cand=ids[r.anchor];
      for(int j:cand){
         int v=sizeg(meet(b[j].core,r.x));if(v<th)continue;
         int s=3*(v-sizeg(b[j].core))+v;
         if(s>score)score=s,best=j;
      }
      if(best<0){cand.push_back(b.size());b.push_back(Bin{r.x,r.anchor,{i}});}
      else{b[best].ix.push_back(i);b[best].core=meet(b[best].core,r.x);}
    }
    cerr<<th<<" "<<b.size()<<"\n";
    if(argc>=2)for(auto&f:b){cout<<f.anchor;show(f.core);for(int i:f.ix)cout<<" "<<i;cout<<"\n";}
  }
}

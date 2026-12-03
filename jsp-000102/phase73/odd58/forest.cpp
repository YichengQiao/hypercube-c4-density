#define main previous
#include "emit.cpp"
#undef main
#define STEP 1
#include "../near247/export.hpp"
// Construct disjoint certificates: at every tree vertex of even depth,
// the subtree can still realize its full matching size without that site.
vector<W> forests(G common,int b){
  Graph core(common);int mate[64];fill(mate,mate+64,-1);
  U seen;
  auto aug=[&](auto&f,int i)->bool{
    while(U u=core.adj[i]&~seen){
      int k=countr_zero(u);seen|=1u<<k;int j=k+32;
      if(mate[j]<0||f(f,mate[j])){mate[i]=j;mate[j]=i;return true;}
    }
    return false;
  };
  for(int i=0;i<32;i++){seen=0;aug(aug,i);}
  vector<pair<W,W>>t;W used=0;
  for(int i=0;i<64;i++){
    if(mate[i]<0){W z=1ull<<i;used|=z;t.emplace_back(z,z);}
    else assert(mate[mate[i]]==i);
  }
  assert(popcount(used)==popcount(core.exposed(~0ull)));
  int slack=(popcount(used)-10)/2;assert(slack==1||slack==2);
  for(bool added=true;added;){
     added=false;
     for(auto &[pos,all]:t){
        W adjacent=hood<0,1,2,3,4,5>(common,pos)&~used;
        if(adjacent){
           int j=countr_zero(adjacent);assert(mate[j]>=0);
           W z=1ull<<mate[j],pair=z|(1ull<<j);assert(!(pair&used));
           pos|=z;all|=pair;used|=pair;added=true;
        }
     }
  }
  assert(!core.exposed(~used));
  sort(t.begin(),t.end(),[](auto x,auto y){
    return pair(popcount(x.first),x.first)>pair(popcount(y.first),y.first);
  });
  int k=slack==2?b:b-2;vector<W> bin(k);W total=0,mask=0;
  for(auto [pos,all]:t){
    assert(pos && !(pos&~all) && !(mask&all));mask|=all;
    for(W a=pos;a;a&=a-1)assert(!core.exposed(all^(a&-a)));
    auto target=min_element(bin.begin(),bin.end(),[](W x,W y){return popcount(x)<popcount(y);});
    *target|=pos;total|=pos;
  }
  assert(mask==used);vector<W>out;
  for(int i=0;i<k;i++){
     if(slack==1)out.push_back(total^bin[i]);
     else for(int j=0;j<i;j++)out.push_back(total^bin[i]^bin[j]);
  }
  return out;
}
int main(int ac,char**av){
 int lim=atoi(av[3]);assert(lim>=4&&lim<=8);long lines=0;Data db(av[1]);ifstream src(av[2],ios::binary);int n;cin>>n;
 vector<G>low(n);
 for(G&g:low){for(U&u:g)cin>>u;g=base.push(g);}
 map<int,long> hist[3];U idx;G g;W keep;uint16_t len;
 int row=-1;long pairs=0;vector<uint16_t>sub;
 while(src.read((char*)&idx,4)){
   src.read((char*)&g,24).read((char*)&keep,8).read((char*)&len,2);
   assert(src&&len>0&&idx<db.b.size());G h=db.b[idx];
   sub.resize(len);src.read((char*)sub.data(),2*len);assert(src);
   row++;if(keep)continue;
   auto j=joint(g,h);W open=Graph(j).exposed(~0ull);hist[1][32+popcount(open)/2]++;
   keep=~0ull;
   for(auto u:sub){
      assert(u<low.size()&&low[u][5]==g[5]&&joint(low[u],g)==g);
      auto c=joint(low[u],h);W op=Graph(c).exposed(~0ull);
      hist[0][32+popcount(op)/2]++;assert(popcount(op)>=12);
      W forced=force(c,op);keep&=forced;
   }
   auto set=forests(j,lim);
   cerr<<row<<" "<<len<<" "<<lines<<" "<<set.size()<<"\n";
   Visit v(g,h);
   for(auto mask:set){
      lines++;hist[2][popcount(mask)]++;
      v.mat[0][5]=v.mat[1][5]=0;
      for(W z=mask;z;z&=z-1){
         int i=countr_zero(z),x=i&31,k=1^(i>>5)^(popcount(U(x))&1);
         v.mat[k][5]|=1u<<x;
      }
      cout<<v.holes;
      for(auto a:v.mat) for(U u:a)cout<<" "<<u;
      for(int d=0;d<5;d++)cout<<" "<<popcount(low[sub[0]][d])+popcount(h[d]);
      cout<<" 37\n";
   }
   pairs+=len;
 }
 assert(!src.gcount());cerr<<row+1<<" "<<pairs<<"\n";
 for(auto&hh:hist){for(auto [x,y]:hh)cerr<<x<<":"<<y<<" ";cerr<<endl;}
}

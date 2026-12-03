#include "../../phase72/bulk/common.hpp"
W always(G c){
  W adj[64]={};
  // Physical labels: an odd vertex with its most significant bit
  // omitted, an even vertex compressed the same way plus 32.
  for(int d=5;d>=0;--d){
    int delta=32+((1<<d)&31);
    for(U w=c[d];w;w&=w-1){
      int i=countr_zero(w),j=i^delta;
      adj[i]|=1ull<<j;adj[j]|=1ull<<i;
    }
  }
  int m[64];fill(m,m+64,-1);
  W seen,ex=~0ull;
  auto dfs=[&](auto &self,int i)->bool{
    while(W q=adj[i]&~seen){
      int j=countr_zero(q&ex?q&ex:q);
      seen|=1ull<<j;
      if(m[j]<0||self(self,m[j])){
        m[j]=i;m[i]=j;ex&=~((1ull<<i)|(1ull<<j));return true;
      }
    }
    return false;
  };
  for(int i=63;i>=32;i--){seen=0;dfs(dfs,i);}
  assert(popcount(ex)==10);
  W fresh=ex,checked=0;
  while(fresh){
     int i=countr_zero(fresh);fresh&=fresh-1;
     for(W q=adj[i]&~checked;q;q&=q-1){
       int j=countr_zero(q),k=m[j];assert(k>=0);
       checked|=1ull<<j;W z=1ull<<k;
       if(!(z&ex)){ex|=z;fresh|=z;}
     }
  }
  return ex;
}
int main(int ac,char**av){
 Data db(av[1]);ifstream src(av[2],ios::binary);int n;cin>>n;
 vector<G>low(n);
 for(G&g:low){for(U&u:g)cin>>u;g=base.push(g);}
 map<int,long> hist[3];U idx;G g;W keep;uint16_t len;
 int row=-1;long pairs=0;vector<uint16_t>sub;
 while(src.read((char*)&idx,4)){
   src.read((char*)&g,24).read((char*)&keep,8).read((char*)&len,2);
   assert(src&&len>0&&idx<db.b.size());G h=db.b[idx];
   sub.resize(len);src.read((char*)sub.data(),2*len);assert(src);
   row++;if(!keep)continue;
   for(auto u:sub){
      assert(u<low.size()&&low[u][5]==g[5]&&joint(low[u],g)==g);
      W r=always(joint(low[u],h));assert(!(keep&~r));
      hist[0][popcount(r)]++;hist[1][popcount(keep)]++;
   }
   hist[2][popcount(keep)]++;
   pairs+=len;
 }
 assert(!src.gcount());cerr<<row+1<<" "<<pairs<<"\n";
 for(auto&hh:hist){for(auto [x,y]:hh)cerr<<x<<":"<<y<<" ";cerr<<endl;}
}

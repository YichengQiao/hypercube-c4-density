#include "../../phase72/bulk/common.hpp"
int main(int ac,char**av){
 Data db(av[1]);ifstream src(av[2],ios::binary);
 int every=atoi(av[3]),offset=atoi(av[4]),n;std::cin>>n;
 vector<G>low(n);vector<long> counts(n),slack(n);
 for(G&g:low){for(U&u:g)cin>>u;g=base.push(g);}
 set<int> ids;if(ac>5){ifstream f(av[5]);int v;while(f>>v)ids.insert(v);}
 map<int,long>hist,weight,sl;U idx;G g;W keep;uint16_t len;
 int row=0;long pairs=0;int last[30000]={};
 while(src.read((char*)&idx,4)){
   src.read((char*)&g,24).read((char*)&keep,8).read((char*)&len,2);
   assert(src&&len>0&&idx<db.b.size());G h=db.b[idx];int selected=0;
   G original{},all={};
   for(int j=0;j<len;j++){
      uint16_t u;src.read((char*)&u,2);assert(src&&u<n);
      if(j==0)all=original=low[u];
      all=joint(all,low[u]);assert(low[u][5]==g[5]&&spectrum(original)==spectrum(low[u]));
      // For each low graph high identities are emitted in strictly increasing order.
      assert(last[u]<int(idx)+1);last[u]=int(idx)+1;
      counts[u]++;slack[u]+=!keep;
   }
   assert(g==all);pairs+=len;hist[len]++;
   for(U a:g)selected+=popcount(a);
   if(!keep)sl[128-selected]++;
   else weight[165-selected-popcount(keep)]++;
   bool pass=every>0&&(row%every)==offset&&(ac<=5||ids.contains(row));row++;
   if(!pass)continue;
   G a[2]={};G layers[2]={g,h};
   for(int i=0;i<2;i++)for(int d=0;d<5;d++)for(U v=layers[i][d];v;v&=v-1){
      int x=countr_zero(v),j=(popcount(U(x))&1)^1;
      int k=(i<<4)|(x% (1<<d))|((x>>(d+1))<<d);
      a[j][d]|=1u<<k;
   }
   for(W z=keep;z;z&=z-1){
      int i=countr_zero(z),x=i&31,j=1^(i>>5)^(popcount(U(x))&1);
      a[j][5]|=1u<<x;
   }
   cout<<(W(~g[5])|(W(~h[5])<<32));
   for(auto &r:a)for(auto v:r)cout<<" "<<v;
   for(int i=0;i<5;i++)cout<<" "<<popcount(original[i])+popcount(h[i]);
   cout<<" 37\n";
 }
 assert(!src.gcount());
 cerr<<row<<" "<<pairs<<endl;
 for(auto p:{hist,weight,sl}){for(auto [k,v]:p)cerr<<k<<" "<<v<<" ";cerr<<endl;}
 for(int u=0;u<n;u++)cerr<<u<<" "<<counts[u]<<" "<<slack[u]<<"\n";
}

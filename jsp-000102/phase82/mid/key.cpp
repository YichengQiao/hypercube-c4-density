// A syndrome key is the complete sorted list of its 55 transformed squares.
#include "../radius/geometry.hpp"
#include <cstdint>
using Key=array<uint16_t,55>;
Key card(V w,int least){
 set<pair<int,int>> fs;
 for(int e:w)for(int d=0;d<8;d++)if(d!=e%8){
   int a=(1<<d)|(1<<(e%8));auto f=make_pair(e/8&~a,a);
   if(!fs.erase(f))fs.insert(f);
 }
 assert(fs.size()==55);int ct[256]={},dirs[8]={};
 for(auto [x,a]:fs){
  for(int t=a;;t=(t-1)&a){ct[x^t]++;if(!t)break;}
  for(int j=0;j<8;j++)dirs[j]+=a>>j&1;
 }
 assert(least==0||*min_element(dirs,dirs+8)==least);
 int maxd=*max_element(ct,ct+256);Key best;best.fill(65535);
 for(int x=0;x<256;x++)if(ct[x]==maxd){
   array<int,21> h[8]{};
   for(auto [u,a]:fs){int y=(x^u)&~a,b=3*popcount(unsigned(y));
     for(int j=0;j<8;j++)h[j][b+((a>>j&1)?0:1+(y>>j&1))]++;
   }
   int p[8];iota(p,p+8,0);stable_sort(p,p+8,[&](int i,int j){return h[i]>h[j];});
   auto rec=[&](auto&&self,int i)->void{
      if(i<8){
       int j=i+1;while(j<8&&h[p[j]]==h[p[i]])++j;
       do{self(self,j);}while(next_permutation(p+i,p+j));return;
      }
      int m[256]={};for(int j=0;j<8;j++)m[1<<p[j]]=1<<j;
      for(int j=1;j<256;j++)m[j]=m[j&-j]|m[j&(j-1)];
      Key k;int n=0;for(auto [u,a]:fs)k[n++]=256*m[(x^u)&~a]+m[a];
      sort(k.begin(),k.end());best=min(best,k);
   };
   rec(rec,0);
 }
 return best;
}
int main(){
 map<Key,int> ids;int v,n,j=0;
 while(cin>>v>>n){
   V w(n);for(auto&e:w)cin>>e;Key k=card(w,v);
   cout<<ids.emplace(k,j++).first->second<<"\n";
 }
}

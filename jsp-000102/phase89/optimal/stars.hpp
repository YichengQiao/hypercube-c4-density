#include "frame.hpp"
#include <sstream>
using Mask=__uint128_t;
int reference(int e){return popcount(unsigned((e/8)&((1<<(e%8))-1)))&1;}
struct Record {uint64_t spin;Mask no;int charge,budget0,budget1;};
struct Join{
 Frame a;int L,coord[256],axis[4][7],pool_pos[2048],first[256];uint64_t on[4]{};
 array<array<vector<Record>,128>,4> lists;
 Join(int l,int r,int limit):a(l,r),L(limit){
   fill(begin(coord),end(coord),-1);fill(begin(pool_pos),end(pool_pos),-1);fill(begin(first),end(first),4);int nv=0;
   for(int i=0;i<int(a.pool.size());i++)pool_pos[a.pool[i]]=i;
   for(int j=0;j<4;j++){int e=a.plus[j],i=0;for(int d=0;d<8;d++)if(d!=e%8)axis[j][i++]=d;
      for(int v:{e/8,endv(e)}){first[v]=min(first[v],j);
         for(int d=-1;d<8;d++){int w=d<0?v:v^(1<<d);if(coord[w]<0)coord[w]=nv++;assert(nv<=64);on[j]|=uint64_t(1)<<coord[w];}
      }}
   for(int j=0;j<4;j++)for(int u=0;u<128;u++)for(int v=0;v<128;v++){
      int e=a.plus[j],x=e/8,y=endv(e);int dx=popcount(unsigned(u)),dy=popcount(unsigned(v));
      if(min(dx,dy)<4||max(dx,dy)>6)continue;
      int left=0,right=0,cost=7-popcount(unsigned(u|v));
      for(auto [w,deg]:{pair(x,dx),pair(y,dy)})if(first[w]==j){int plus=0;for(int f:a.plus)plus+=w==f/8||w==endv(f);
           int d=deg+plus;if(d>=8){cost=9;break;}cost+=d==7;
           if(deg==4)(popcount(unsigned(w))&1?right:left)++;}
      if(cost>L||left>1||right>1)continue;
      uint64_t spin=uint64_t(reference(e))<<coord[y];
      for(int k=0;k<7;k++)for(auto [w,val]:{pair(x,u),pair(y,v)}){
         int b=axis[j][k],q=w^(1<<b);int bit=((val>>k)&1)^reference(edge(w,b))^int((spin>>coord[w])&1);
         spin|=uint64_t(bit)<<coord[q];}
      if(spin>>coord[0]&1u)spin^=on[j];
      auto known=[&](int f){int i=coord[f/8],k=coord[endv(f)];return i>=0&&k>=0&&(on[j]>>i&1)&&(on[j]>>k&1);};
      auto present=[&](int f){return ((spin>>coord[f/8])^(spin>>coord[endv(f)])^reference(f))&1;};
      bool ok=true;for(int f=0;f<2048;f++)if((a.old[f]||a.add[f])&&known(f)&&present(f)!=a.old[f]){ok=false;break;}
      if(!ok)continue;Mask no=0;for(int f:a.pool)if(known(f)&&!present(f))no|=Mask(1)<<pool_pos[f];
      lists[j][u&v].push_back({spin,no,cost,left,right});
   }
 }
};

// All triples on a fixed twelve-edge prefix. No loss-based branching.
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int t[2048][7],counted[2048],dirs[1793],joined[1024][1024],w[15];
long probes=0,ok=0;
int tip(int e){return e/8^(1<<(e%8));}
bool valid(){
   unsigned char odd[1793]={};int deg[256]={},sp[8][2]={},d[8]={};
   for(int e:w){
      ++deg[e/8];++deg[tip(e)];
      if(deg[e/8]>4||deg[tip(e)]>4)return false;
      for(int j=0;j<8;j++)if(j!=e%8)++sp[j][e>>(j+3)&1];
      for(int f:t[e]){
          auto bits=unsigned(dirs[f]);
          int h=(odd[f]^=1)?1:-1;
          d[countr_zero(bits)]+=h;d[bit_width(bits)-1]+=h;
      }
   }
   int v=w[7]/8;
   if(deg[v]>3||deg[128+v]>3)return false;
   for(int e:w)if(all_of(begin(t[e]),end(t[e]),[&](int i){return odd[i];}))return false;
   int sum=0;
   for(int j=0;j<8;j++){
      sum+=d[j];
      if(d[j]<9||2*min(sp[j][0],sp[j][1])+d[j]<15)return false;
   }
   assert(sum==110&&d[7]==9);
   return true;
}
int main(){
   int n=0;
   for(int i=0;i<8;i++)for(int j=0;j<i;j++)for(int x=0;x<256;x++)if(!(x>>i&1)&&!(x>>j&1)){
       dirs[++n]=(1<<i)|(1<<j);
       int p[4]={8*x+i,8*x+j,8*(x+(1<<i))+j,8*(x+(1<<j))+i};
       for(int e:p){
           t[e][counted[e]++]=n;
           for(int f:p)if(e!=f&&tip(e)<128&&tip(f)<128)joined[e][f]=n;
       }
   }
   assert(n==1792);
   while(cin>>w[0]){
       for(int i=1;i<12;i++)cin>>w[i];
       int u[1793]={},d=0,l[1024]={};bool used[1024]={},excluded[1024]={};
       for(int i=0;i<12;i++){
           for(int f:t[w[i]])d+=(u[f]^=1)?1:-1;
           if(i<7)excluded[w[i]-1024]=1;
           if(i>=8)used[w[i]]=1;
       }
       vector<int>pool;
       for(int e=0;e<1024;e++)if(counted[e]==7&&tip(e)<128){
           if(e/8==w[7]/8||tip(e)==w[7]/8)excluded[e]^=1;
           if(used[e]||excluded[e])continue;
           for(int f:t[e])l[e]+=u[f];
           pool.push_back(e);
       }
       assert(pool.size()==438);
       int a[1793]={};
       for(int f=1;f<=1792;f++)a[f]=u[f]?-1:1;
       for(unsigned i=0;i<pool.size();i++)for(unsigned j=0;j<i;j++)for(unsigned k=0;k<j;k++){
           ++probes;
           int x=pool[i],y=pool[j],z=pool[k],p=joined[x][y],q=joined[x][z],r=joined[y][z];
           int g=l[x]+l[y]+l[z]+a[p]+a[q]+a[r]-2*(p==q)*a[p];
           if(d+21-2*g!=55)continue;
           w[12]=x;w[13]=y;w[14]=z;
           if(!valid())continue;
           ++ok;for(int e:w)cout<<e<<" ";cout<<"\n";
       }
   }
   cerr<<probes<<" "<<ok<<"\n";
}

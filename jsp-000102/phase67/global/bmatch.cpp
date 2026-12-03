#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
int a[16][16],m[16],nsol,limit,nnode,x[16][16];
bool dump;
void dfs(int mask);
void distribute(int i,int k,int z,int mask){
  if(nsol>=limit)return;
  if(k==16){if(z==0)dfs(mask^(1<<i));return;}
  if(!(mask>>k&1)){distribute(i,k+1,z,mask);return;}
  int hi=min({z,m[k],a[i][k]});
  for(int v=0;v<=hi && nsol<limit;v++){
    x[i][k]=x[k][i]=v;m[k]-=v;distribute(i,k+1,z-v,mask);m[k]+=v;
  }
  x[i][k]=x[k][i]=0;
}
void dfs(int mask){
 nnode++;
 if(mask==0){nsol++;if(dump){
   for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)if(i/2!=j/2)putchar('0'+x[i][j]);
   putchar('\n');}return;}
 int chosen=-1,bnd=100000000;
 for(int i=0;i<16;i++)if(mask>>i&1){
   int dp[45]={1},tot=0;
   for(int j=0;j<16;j++)if(mask>>j&1 && a[i][j]){
      int u=min(a[i][j],m[j]);tot+=u;
      if(!u)continue;
      for(int w=m[i];w>=0;w--)for(int k=1;k<=min(w,u);k++)dp[w]+=dp[w-k];
   }
   if(m[i]>tot||dp[m[i]]==0)return;
   if(dp[m[i]]<bnd){chosen=i;bnd=dp[m[i]];}
 }
 distribute(chosen,0,m[chosen],mask);
}
int main(int argc,char**argv){limit=argc>1?atoi(argv[1]):100;dump=argc>2;
 int n;if(scanf("%d",&n)!=1)return 1;
 for(int b=0;b<n;b++){
   for(auto&v:m)if(scanf("%d",&v)!=1)return 1;
   for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){
       if(scanf("%d",&a[i][j])!=1)return 1;a[j][i]=a[i][j];}
   for(int i=0;i<16;i++){
       int total=0;for(int j=0;j<16;j++)total+=a[i][j];
       assert(total<=28 && m[i]>=0 && m[i]<=28);
   }
   nsol=nnode=0;dfs(65535);printf("%d %d %d\n",b,nsol,nnode);
 }
}


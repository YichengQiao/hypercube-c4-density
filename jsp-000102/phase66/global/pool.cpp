#include <algorithm>
#include <array>
#include <cstdio>
using namespace std;
int main(){
  int id,heavy;
  while(scanf("%d%d",&id,&heavy)==2){
    int ell[16],m[16];for(int &e:ell)if(scanf("%d",&e)!=1)return 1;
    for(int &x:m)if(scanf("%d",&x)!=1)return 1;
    int c[35][35]={};
    for(int i=0;i<16;i++){
      c[32][i]=c[i+16][33]=m[i];c[i][34]=c[34][i+16]=2*ell[i];
      for(int j=0;j<16;j++)if(i/2!=j/2)
        for(int x:{0,15,113})
          c[i][16+j]^=(((x>>(i/2))&1)==i%2 && ((x>>(j/2))&1)==j%2);
    }
    int total=0;unsigned S=0,T=0;
    while(true){
      int q[35],p[35];fill(p,p+35,-1);q[0]=32;p[32]=32;int n=1;
      for(int k=0;k<n && p[33]<0;k++)for(int j=0;j<35;j++)if(c[q[k]][j] && p[j]<0){p[j]=q[k];q[n++]=j;}
      if(p[33]<0){for(int k=0;k<16;k++){if(p[k]>=0)S+=1<<k;if(p[k+16]>=0)T+=1<<k;}break;}
      int w=68;for(int j=33;j!=32;j=p[j])w=min(w,c[p[j]][j]);
      for(int j=33;j!=32;j=p[j]){c[p[j]][j]-=w;c[j][p[j]]+=w;}total+=w;
    }
    printf("%d %d %d %u %u\n",id,heavy,total,S,T);
  }
}


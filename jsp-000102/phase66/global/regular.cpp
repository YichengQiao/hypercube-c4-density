#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <queue>
#include <vector>
using namespace std;
using W=array<unsigned char,7>;
using G=array<array<int,34>,34>;
int base[16][16],m[16],l[16],h;
long long leaves,hits;
bool cutOutput=false;
unsigned lastCut;
W word;
vector<int> stack;
int score[16],last[16];
bool flow(){
  G cap{};
  for(int i=0;i<16;i++){cap[32][i]=m[i];cap[16+i][33]=m[i];for(int j=0;j<16;j++)cap[i][16+j]=base[i][j];}
  for(auto b:word){int i=b/16,j=b%16;cap[i][16+j]+=2;cap[j][16+i]+=2;}
  int total=0;
  while(total<68){
    int pred[34],q[34],n=0;fill(pred,pred+34,-1);q[n++]=32;pred[32]=32;
    for(int k=0;k<n && pred[33]<0;k++){int i=q[k];for(int j=0;j<34;j++)if(pred[j]<0 && cap[i][j]){q[n++]=j;pred[j]=i;}}
    if(pred[33]<0){lastCut=0;for(int j=0;j<16;j++)if(pred[j]>=0)lastCut|=1u<<j;return false;}
    int v=68;for(int x=33;x!=32;x=pred[x])v=min(v,cap[pred[x]][x]);
    for(int x=33;x!=32;x=pred[x]){cap[pred[x]][x]-=v;cap[x][pred[x]]+=v;}
    total+=v;
  }return true;
}
void dfs(int k,int prevA=-1,int prevB=-1){
  if(k==7){leaves++;if(flow()){
    hits++;printf("pair");for(int i=0;i<7;i++)printf(" %u",unsigned(word[i]));printf("\n");
  }else if(cutOutput){printf("cut %u",lastCut);for(auto z:word)printf(" %u",unsigned(z));printf("\n");}return;}
  int a=0;while(a<16 && !l[a])a++;
  if(a==16)return;
  l[a]--;int floor=(prevA==a?prevB:a+1);
  for(int b=floor;b<16;b++)if(l[b]&&a/2!=b/2){
    l[b]--;word[k]=16*a+b;dfs(k+1,a,b);l[b]++;
  }
  l[a]++;
}
int main(int argc,char**){cutOutput=argc>1;
  int roots[]={0,15,113}; for(int i=0;i<16;i++)for(int j=0;j<16;j++)if(i/2!=j/2){
    for(auto x:roots)base[i][j]^=(((x>>(i/2))&1)==i%2 && ((x>>(j/2))&1)==j%2);
  }
  int id;
  while(scanf("%d %d",&id,&h)==2){
    for(auto &v:l)if(scanf("%d",&v)!=1)return 1;
    for(auto &v:m)if(scanf("%d",&v)!=1)return 1;
    leaves=hits=0;dfs(0);printf("%d %d %lld %lld\n",id,h,leaves,hits);
  }
}


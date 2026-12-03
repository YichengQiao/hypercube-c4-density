#include<bits/stdc++.h>
using namespace std;
using E=array<unsigned char,128>;
int matches(E a,E b){
 int mate[128],seen[128]={};
 fill(mate,mate+128,-1);
 int step=0;
 auto dfs=[&](auto&&f,int i)->bool{
    for(unsigned m=a[i]&b[i];m;m&=m-1){
       int j=i^(m&-m);
       if(seen[j]==step)continue;
       seen[j]=step;
       if(mate[j]==-1||f(f,mate[j])){mate[j]=i;return true;}
    }
    return false;
 };
 int r=0;
 for(int i=0;i<128;i++)if(!__builtin_parity(i)){step++;r+=dfs(dfs,i);}
 set<int> distinct;
 for(int j=0;j<128;j++)if(mate[j]!=-1){
    int i=mate[j],b0=i^j;
    assert(__builtin_popcount(b0)==1&&(a[j]&b[j]&b0)!=0);
    assert(__builtin_parity(j));
    distinct.insert(i);
 }
 assert(distinct.size()==r);
 return r;
}
int main(){
 vector<E> xs;
 for(int n;cin>>n;){
    E a={};
    for(int j=0;j<n;j++){
      int u,v;cin>>u>>v;
      int m=u^v;assert(__builtin_popcount(m)==1);
      a[u]|=m;a[v]|=m;
    }
    xs.push_back(a);
 }
 assert(xs.size()==24);
 map<int,int> hist;
 for(int i=16;i<24;i++){
    array<int,7> rem={85,85,85,85,85,85,88},q={39,40,41,42,42,43,52};
    for(int v=0;v<128;v++)for(int d=0;d<7;d++)if(xs[i][v]&(1<<d)&~v)rem[d]--;
    assert(rem[5]==39&&rem[6]==52);
    array<int,7> p={0,1,2,3,4,5,6};
    do{
       bool valid=true;
       for(int j=0;j<7;j++)if(q[j]!=rem[p[j]])valid=false;
       if(!valid)continue;
       int mask[128]={};
       for(int x=1;x<128;x++)mask[x]=mask[x&(x-1)]^(1<<p[__builtin_ctz(x)]);
       for(int j=0;j<16;j++)for(int w=0;w<128;w++){
          E near;
          for(int v=0;v<128;v++)near[mask[v]^w]=mask[xs[j][v]];
          hist[matches(near,xs[i])]++;
       }
    }while(next_permutation(p.begin(),p.end()-1));
 }
 for(auto [r,v]:hist)cout<<r<<" "<<v<<"\n";
}

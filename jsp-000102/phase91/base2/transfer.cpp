#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
using W=array<U,7>;
using A=array<int,7>;
int bitless(int v,int i){int h=1<<i;return v%h+((v>>(1+i))<<i);}
U slot(int v,int i){return U(1)<<bitless(v,i);}
int main(){
 int k,n,l;cin>>k>>n>>l;
 vector<W>g(n),base(l);
 unordered_map<U,vector<int>>at;
 for(int i=0;i<n;i++){
   for(auto&r:g[i])cin>>r;
   at[g[i][6]].push_back(i);
 }
 for(auto&b:base)for(auto&r:b)cin>>r;
 vector<A>perms; A p{0,1,2,3,4,5,6};
 do{
   bool ok=true;
   for(int j=0;j<7;j++)if(popcount(g[0][j])!=popcount(g[0][p[j]]))ok=false;
   if(ok)perms.push_back(p);
 }while(next_permutation(p.begin(),p.end()));
 assert(perms.size()==(k==2?4:24));
 for(int j=0;j<l;j++){
   const W&h=base[j];vector<bool>seen(n);
   for(int m=0;m<int(perms.size());m++){
    auto p=perms[m];
    for(int t=0;t<128;t++){
     W b{};
     for(int i=0;i<7;i++)for(U x=h[i];x;x&=x-1){
      int v=countr_zero(x),o=v+(v>>i<<i),w=t;
      for(int k=0;k<7;k++)if(o>>k&1)w^=1<<p[k];
      b[p[i]]|=slot(w,p[i]);
     }
     for(U x=b[6];x;x&=x-1)for(U y=x&(x-1);y;y&=y-1){
       int a=countr_zero(x),c=countr_zero(y);
       auto it=at.find(b[6]^(U(1)<<a)^(U(1)<<c));
       if(it==at.end())continue;
       for(int id:it->second){
         if(seen[id])continue;
         for(int w=0;w<4;w++){
            int u=a+64*(w&1),v=c+32*(w&2);
            bool ok=true;
            for(int i=0;i<6&&ok;i++)
               if (b[i]&~(g[id][i]|slot(u,i)|slot(v,i)))ok=false;
            if(!ok)continue;
            cout<<j<<' '<<id<<' '<<m<<' '<<t<<' '<<u<<' '<<v<<'\n';
            seen[id]=true;break;
         }
       }
     }
    }
   }
 }
}

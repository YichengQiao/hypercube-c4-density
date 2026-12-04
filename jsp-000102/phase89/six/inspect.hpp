#include "links.hpp"
#include <map>
using B=uint64_t;
struct Inspect {
 vector<Face> faces;int ix[2048][8]{};
 array<int,6> m;
 array<int,9> a;
 int cnt[2048]{},num[1792]{},sz=0,queue[132]{};
 bool del[2048]{};
 array<int,64> cand;
 int nn;
 B bad[64],three;
 long long avail=0,done[10]{}, maxsize=0;
 Inspect(){
   for(int x=0;x<256;x++)for(int i=0;i<8;i++)if(!(x>>i&1))
    for(int j=0;j<i;j++)if(!(x>>j&1)){
      auto f=square(edge(x,i),j);
      for(int e:f)ix[e][(e%8)^i^j]=faces.size();
      faces.push_back(f);
    }
 }
 bool co(int e,int f){
    int d=popcount(unsigned((e/8^f/8)&~((1<<(e%8))|(1<<(f%8)))));
    return e%8==f%8 ? d==1 : d==0;
 }
 long long ok[10]{},test=0,pass=0;
 bool pin(Links&l,int e,int v){return l.pin(e/8,e%8,v)>=0;}
 bool on(Links&l,int e){
   if(!pin(l,e,0))return false;
   for(int k=0;k<8;k++)if(k!=e%8){
      bool b=num[ix[e][k]]>0;
      if(!pin(l,edge(e/8^(1<<k),e%8),b))return false;
      if(b&&(!pin(l,edge(e/8,k),1)||!pin(l,edge(endv(e),k),1)))return false;
   }
   return true;
 }
 bool degree(Links&l,int n){
    pair<int,int> range[256];for(auto& x:range)x={n==9?5:4,6};
    for(int i=0;i<n;i++){
       int e=a[i],k=cnt[e];for(int v:{e/8,endv(e)})
          range[v]={k==3?5:4,k==1?4:5};
    }
    for(int j=0;j<n+6;j++){
       int e=j<6?m[j]:a[j-6];
       for(int v:{e/8,endv(e)}){
          int yes=0,no=0,mi=0,ma=0;
          for(int i=0;i<8;i++){
              int b=l.value(v,i);yes+=b==1;no+=b==0;
              auto [x,y]=range[v^(1<<i)];x-=5;y-=5;
              mi+=b==-1?min(x,-y):b?x:-y;
              ma+=b==-1?max(y,-x):b?y:-x;
          }
          auto&[lo,hi]=range[v];
          lo=max(lo,yes);hi=min(hi,8-no);
          if(lo>hi||12-2*lo<mi||12-2*hi>ma)return false;
       }
       if(j>=6){
          auto [l,r]=range[e/8];auto [a,b]=range[endv(e)];
          if(l+a>cnt[e]+7||r+b<cnt[e]+7)return false;
       }
    }
    return true;
 }
 void finish(Links&l){
    test++;int C=19;
    for(int e:m){
       int p=0;for(int k=0;k<8;k++)if(k!=e%8){
         int i=ix[e][k];bool pos=false;
         for(int f:faces[i])pos|=find(a.begin(),a.end(),f)!=a.end();
         if(num[i]>=2 && (!pos || num[i]==3)){
             int first=4096;for(int f:faces[i])if(del[f])first=min(first,f);
             C+=e==first;
         }
         p+=pos&&num[i]==1;
       }
       if(p<2)return;
    }
    pass++;cout<<105-2*C;for(int e:m)cout<<" "<<e;for(int e:a)cout<<" "<<e;cout<<'\n';
 }
 void extend(Links&l,int n,int k){
   if(!degree(l,n))return;
   if(n==9){finish(l);return;}
   for(int i=k;i<sz;i++){int e=queue[i];if(cnt[e]!=1||del[e])continue;
     if(any_of(a.begin(),a.begin()+n,[&](int f){return co(f,e);}))continue;
     Links u=l;if(!on(u,e))continue;
     a[n]=e;extend(u,n+1,i+1);
   }
 }
 void end(int n){
    done[n]++;Links l;
    for(int e:m)if(!pin(l,e,1))return;
    for(int i=0;i<n;i++)if(!on(l,a[i]))return;
    ok[n]++;extend(l,n,0);
 }
 void dfs(B c,int n,int left){
    if(left==0){end(n);return;}
    if(n==9)return;
    while(c){
       if(min(9-n,popcount(c))+min(9-n,popcount(c&three))<left)return;
       int k=countr_zero(c);c&=c-1;
       int e=cand[k],g=cnt[e]-1;if(g>left)continue;
       a[n]=e;dfs(c&~bad[k],n+1,left-g);
    }
 }
 void act(){
   nn=0;three=0;
   for(int i=0;i<sz;i++){int e=queue[i];if(!del[e]&&cnt[e]>=2&&cnt[e]<=3){
      if(cnt[e]==3)three|=1ull<<nn;
      cand[nn++]=e;
   }}
   if(nn+popcount(three)<10||!three)return;
   avail++;maxsize=max(maxsize,(long long)nn);
   for(int i=0;i<nn;i++){
     bad[i]=0;
     for(int j=i+1;j<nn;j++)if(co(cand[i],cand[j]))bad[i]|=1ull<<j;
   }
   dfs((1ull<<nn)-1,0,10);
 }
 void run(const int* first,int extra){
   copy(first,first+5,m.begin());m[5]=extra;sz=0;bool ok=true;
   for(int e:m){
     del[e]=true;
     for(int k=0;k<8;k++)if(e%8!=k){
        int f=ix[e][k];
        if(!num[f]++)for(int b:faces[f]){if(!cnt[b]++)queue[sz++]=b;}
        if(num[f]>3)ok=false;
     }
   }
   if(ok)act();
   for(int e:m){del[e]=false;for(int k=0;k<8;k++)if(k!=e%8)num[ix[e][k]]=0;}
   for(int i=0;i<sz;i++)cnt[queue[i]]=0;
 }
 void summary(){for(auto x:ok)cerr<<x<<' ';cerr<<test<<' '<<pass<<endl;
    cerr<<avail<<" "<<maxsize<<" ";for(auto x:done)cerr<<x<<" ";cerr<<endl;
 }
};

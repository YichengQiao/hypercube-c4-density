#include <bits/stdc++.h>
using namespace std;
using V=array<int,4>;
V sum(V x,V y,int s=1){for(int k=0;k<4;k++)x[k]+=s*y[k];return x;}
struct Board{V cells,C; array<int,2> joins;};
int main(){
 int q,p,n,g;cin>>q>>p>>n>>g;
 vector<V>tot(q);vector<int>link(q);vector<set<V>>E(q);
 for(int i=0;i<q;i++){cin>>link[i];for(int &a:tot[i])cin>>a;}
 for(int i=0;i<p;i++){int j;V a;cin>>j;for(int&x:a)cin>>x;E[j].insert(a);}
 vector<Board>b(n);
 map<V,vector<int>>tor;
 for(int i=0;i<n;i++){
    auto&t=b[i];for(int&j:t.cells)cin>>j;for(int&x:t.C)cin>>x;
    for(int k:{0,1})t.joins[k]=link[t.cells[k]]+link[t.cells[k+2]];
    tor[sum(tot[t.cells[1]],tot[t.cells[3]])].push_back(i);
 }
 // Enumerate the b=1 row and fill the b=0 row by subtracting from
 // the two column totals. Test both sides of every tile split.
 map<V,bool>memo;
 auto fit=[&](int i,int j,int h,int k){
    V a{i,j,h,k};auto f=memo.find(a);if(f!=memo.end())return f->second;
    for(auto t10:E[j]){
       auto t11=sum(tot[j],t10,-1);
       auto t01=sum(tot[k],t11,-1);
       auto t00=sum(tot[h],t10,-1);
       if(sum(t00,t01)==tot[i]&&E[i].count(t00)&&E[i].count(t01)
        &&E[j].count(t11)&&E[h].count(t00)&&E[h].count(t10)&&E[k].count(t01)&&E[k].count(t11))return memo[a]=true;
    }
    return memo[a]=false;
 };
 vector<vector<int>>rel(n);
 for(const auto&[v,ix]:tor)for(int i:ix)for(int j:ix){
    bool ok=true;
    for(int k:{1,0})if(b[i].joins[k]>b[j].C[k+2]||b[j].joins[k]>b[i].C[k+2]
       ||!fit(b[i].cells[k],b[i].cells[k+2],b[j].cells[k],b[j].cells[k+2])){ok=false;break;}
    if(ok)rel[i].push_back(j);
 }
 for(int k=0;k<g;k+=2){
    vector<array<int,2>> price[2];
    for(auto&v:price){
       int z;cin>>z;v.assign(n,{100,100});
       while(z--){int i;cin>>i;cin>>v[i][0]>>v[i][1];}
    }
    for(int a:{0,1}){
       cout<<k+a;
       for(int i=0;i<n;i++)if(price[a][i][0]<100){
          int lo=41,hi=-1;
          for(int j:rel[i]){
             int v=price[a][i][0]+price[1-a][j][1],w=price[1-a][j][0]+price[a][i][1];
             if(v>43||w>43)continue;
             lo=min(lo,b[j].joins[0]);hi=max(hi,b[j].joins[0]);
          }
          if(lo<=hi)cout<<' '<<i<<' '<<hi<<' '<<40-lo;
       }
       cout<<'\n';
    }
 }
}

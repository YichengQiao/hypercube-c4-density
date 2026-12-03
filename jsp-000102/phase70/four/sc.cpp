#include<bits/stdc++.h>
using namespace std;
using V=array<int,5>;
int sum(V v){return accumulate(v.begin(),v.end(),0);}
V add(V v,V w){for(int i=0;i<5;i++)v[i]+=w[i];return v;}
using T=map<V,array<set<V>,2>>;
int main(){
 T t;set<array<V,2>> bc;int n;array<pair<int,int>,5> in;
 while(cin>>n){
  for(auto &[x,y]:in)cin>>x>>y;
  do{V x,y;for(int i=0;i<5;i++)tie(x[i],y[i])=in[i];
    if(sum(x)>=54)t[x][n-131].insert(y);
    if(sum(x)+sum(y)==n-24)bc.insert({x,y});
  }while(next_permutation(in.begin(),in.end()));
 }
 int S=0;long L=0;long M=0;
 map<array<int,5>,int> count;
 for(auto &[a,P]:t){
 if(!is_sorted(a.begin(),a.end()))continue;
 for(auto &[b,Q]:t){
 if(sum(a)>sum(b)||sum(a)+sum(b)<110)continue;
 bool ok=true;for(int i=1;i<5;i++)if(a[i]==a[i-1]&&b[i]<b[i-1])ok=false;
 if(!ok)continue;
 V c=add(a,b);int m=sum(c);S++;
 set<pair<int,V>> U;
 for(int j=1;j<=1;j++)for(int k=1;k<=1;k++){
   int z=j+k,near=248-z;
   for(V x:P[j])for(V y:Q[k]){
    V h=add(x,y);int s=sum(h),p=m+s+near-425;
    if(s<106||s>108||p<39+(near==247)||p>44)continue;
    if(s>=107&&!bc.count({x,y}))continue;
    bool good=true;for(int i=0;i<5;i++){
      int q=85-c[i]-h[i];if(q<near-208||q>44||h[i]>24)good=false;}
    if(good)U.insert({near,h});
   }
 }
 L+=U.size();M+=U.size()*U.size();
 for(auto [r,h]:U)for(auto [s,k]:U){
    if(make_pair(r,h)>make_pair(s,k)||m+sum(h)+sum(k)<325)continue;
    V low;bool good=true;for(int i=0;i<5;i++){low[i]=85-c[i]-h[i]-k[i];if(low[i]>20)good=false;}
    if(good){
      cout<<r<<' '<<s;
      for(auto vv:{a,b,h,k,low})for(int q:vv)cout<<' '<<q;
      cout<<'\n';
      count[{r,s,m,sum(h),sum(k)}]++;
    }
 }
 }}
 cerr<<S<<" "<<L<<" "<<M<<endl;
 for(auto [x,v]:count){for(int a:x)cerr<<a<<" ";cerr<<v<<endl;}
}


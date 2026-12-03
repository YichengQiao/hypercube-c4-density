#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;using S=array<int,6>;
map<S,map<W,int>> bins;
int main(){
 int n;W h;
 while(cin>>n>>h){
  S raw,p,ord;
  for(auto &v:raw)cin>>v;
  iota(p.begin(),p.end(),0);
  stable_sort(p.begin(),p.end(),[&](int i,int j){return raw[i]<raw[j];});
  for(int i=0;i<6;i++)ord[i]=raw[p[i]];
  W k=0;
  for(int x=0;x<64;x++)if(h>>x&1){
    int y=0;for(int i=0;i<6;i++)if(x>>p[i]&1)y|=1<<i;
    k|=W(1)<<y;
  }
  bins[ord][k]++;
 }
 for(auto &[ord,q]:bins){
  vector<pair<int,W>> ops;
  for(int j=0;j<6;j++){
    int t=1<<j;W l=0,s=0;
    for(int x=0;x<64;x++){
      if(!(x&t))l|=W(1)<<x;
      if((x&(3*t))==t)s|=W(1)<<x;
    }
    ops.emplace_back(t,l);
    if(j<5&&ord[j]==ord[j+1])ops.emplace_back(t,s);
  }
  while(!q.empty()){
    W k=q.begin()->first;int cnt=0;
    unordered_set<W> seen={k}; vector<W> todo={k};
    for(size_t i=0;i<todo.size();i++){
      W x=todo[i];
      auto it=q.find(x);
      if(it!=q.end()){cnt+=it->second;q.erase(it);}
      for(auto [t,b]:ops){
        W m=(x^(x>>t))&b,y=x^m^(m<<t);
        if(seen.insert(y).second)todo.push_back(y);
      }
    }
    cout<<*min_element(todo.begin(),todo.end())<<" "<<cnt;
    for(int v:ord)cout<<" "<<v;
    cout<<"\n";
  }
 }
}

#include "common.h"
using Profile=array<int,6>;
set<Profile> spectra;
bool accepted(S q){
 Profile s;
 for(int j=0;j<5;j++)s[j]=q[j];
 s[5]=247-accumulate(q.begin(),q.end(),0);
 sort(s.begin(),s.end());return spectra.count(s);
}
void checkHigh(){
 map<tuple<int,int>,array<int,3>> cnt;map<S,int> prof;
 for(auto &[t,id,j,x,y,w]:roots){
  int lo=t==132?110:111;
  for(auto &[n1,d,u]:extend(x))if(n(d)>=lo-56) for(auto &[n2,e,v]:extend(y)) if(n1+n2==263&&n(d)+n(e)>=lo){
    auto &a=cnt[{t,n(d)+n(e)}];
    a[0]++;
    auto h=~(w&u&v);
    if(N(h)-matching(d,e,h)<11)continue;
    a[1]++;
    auto s=spec(x)+spec(y)+spec(d)+spec(e);
    for(auto &q:s)q=85-q;
    sort(s.begin(),s.end());
    if(!accepted(s))continue;
    a[2]++;prof[s]++;
    {
        assert((s==S{40,41,42,42,43})&&N(h)==11);
        cout<<"live "<<id<<" "<<j<<" "<<t<<" "<<n(d)+n(e);
        for(auto g:{x,y,d,e})for(auto w:g)cout<<" "<<w;
        cout<<" "<<w<<" "<<u<<" "<<v<<" "<<h<<"\n";
    }
  }
 }
 for(auto [k,a]:cnt){cout<<get<0>(k)<<" "<<get<1>(k);for(int v:a)cout<<" "<<v;cout<<"\n";}
 for(auto [s,a]:prof){for(int x:s)cout<<x<<" ";cout<<" : "<<a<<"\n";}
}
using Side=tuple<G,G,uint32_t>;
map<pair<int,int>,vector<Side>> low;

void checkLow(){
 for(auto &[f,tab]:lookup){
   if(n(f)!=56)continue;
   for(auto &[t,c,u]:tab)low[{t,n(c)}].emplace_back(c,f,u);
 }
 for(int count=0;count<=105;count++){
    vector<Side>& L=low[{132,count}],&R=low[{131,105-count}];
    if(L.empty()||R.empty())continue;
    long hits=0,cov=0;
    for(auto &[a,b,u]:L){
       auto z=spec(a)+spec(b);
       for(auto &[c,d,v]:R){
          auto s=spec(c)+spec(d);
          for(int i=0;i<3840;i+=32){
             auto &p=maps[i];
             S q;for(int k=0;k<5;k++)q[k]=85-z[p.p[k]]-s[k];
             if(!accepted(q))continue;
             hits++;
             for(int j=i;j<i+32;j++){
                auto &p=maps[j];
                G r=p(c);
                if(matching(a,r,~0u)>7)continue;
                cov++;
             }
          }
       }
    }
    cout<<"low "<<count<<" "<<L.size()<<" "<<R.size()<<" "<<hits<<" "<<cov<<"\n";
 }
}
int main(int argc,char**argv){
 int size;cin>>size;
 while(size--){Profile s;for(int& a:s)cin>>a;spectra.insert(s);}
 init();checkHigh();checkLow();return 0;
}

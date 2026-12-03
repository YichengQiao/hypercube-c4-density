#include "common.h"
using Side=tuple<G,G,uint32_t>;
map<int,vector<Side>> low;
set<S> allow={{40,40,40,44,44},{40,40,42,42,44},{40,42,42,42,42}};
#include "match.h"
int main(int argc,char**argv){
 int stride=(argc==2?atoi(argv[1]):1);
 boot();
 init();
 for(auto &[f,tab]:lookup){
   if(n(f)!=56)continue;
   for(auto &[t,c,u]:tab)if(t==131)low[n(c)].emplace_back(c,f,u);
 }
 for(int count=0;count<=52;count++){
    auto &L=low[count],&R=low[105-count];
    if(L.empty()||R.empty())continue;
    sort(L.begin(),L.end());
    map<S,vector<Side>> bucket;
    for(auto &z:R)bucket[spec(get<0>(z))+spec(get<1>(z))].push_back(z);
    long hits=0,cov=0;map<S,int> prof;
    for(int aindex=0;aindex<L.size();aindex+=stride){
       auto [a,b,u]=L[aindex];
       G trial[3840];
       for(int i=0;i<3840;i++)trial[i]=maps[i].inverse()(a);
       auto z=spec(a)+spec(b);
       for(auto &[s,vectors]:bucket){
          for(int i=0;i<3840;i+=32){
             auto &p=maps[i];
             S q;for(int k=0;k<5;k++)q[k]=85-z[p.p[k]]-s[k];
             sort(q.begin(),q.end());if(!allow.count(q))continue;
             S q0=spec(a);
             for(auto &[c,d,v]:vectors){
                 S qp=spec(c);
                 for(int k=0;k<5;k++)qp[k]+=q0[p.p[k]];
                 sort(qp.begin(),qp.end());
                 if(qp[0]<19||qp[4]>23)continue;
                 hits++;prof[qp]++;
                 for(int j=i;j<i+32;j++)cov+=test(trial[j],c);
             }
          }
       }
    }
    for(auto &[q,n]:prof){for(auto z:q)cout<<z<<" ";cout<<" : "<<n<<"\n";}
    cout<<"low "<<count<<" "<<L.size()<<" "<<R.size()<<" "<<hits<<" "<<cov<<"\n";
 }
}

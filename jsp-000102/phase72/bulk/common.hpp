#include "../repeat/engine.hpp"
struct Data{
 vector<G>b;
 map<V,pair<int,int>>spec;
 Data(const char* file){
    ifstream f(file);vector<G>samples(122);vector<int>mass;
    for(auto&g:samples){
       for(auto &w:g)f>>w;
       int k;f>>k;mass.push_back(k);
    }
    assert(f);map<V,vector<G>>all;
    vector<Move>maps;V p={0,1,2,3,4,5};
    do{for(int t=0;t<64;t++)maps.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()));
    vector<G>orbit(46080);
    for(int k=0;k<122;k++){
       G g=samples[k];for(int i=0;i<46080;i++)orbit[i]=maps[i].push(g);
       sort(orbit.begin(),orbit.end());
       int n=unique(orbit.begin(),orbit.end())-orbit.begin();
       assert(n==mass[k]);
       for(int i=0;i<n;i++)all[spectrum(orbit[i])].push_back(orbit[i]);
    }
    b.reserve(3375360);
    for(auto &[p,a]:all){int n=b.size();b.insert(b.end(),a.begin(),a.end());spec[p]={n,b.size()};}
    assert(b.size()==3375360);
 }
};
struct Row{W H;G q[2];V req;bool read(){
  W holes;if(!(cin>>holes))return false;
  H=0;for(U i=0;i<64;i++)if(!(holes>>i&1))H|=1ull<<((i&31)+(popcount(i)%2==0?32:0));
  for(G &s:q){for(auto &w:s)cin>>w;s=base.push(s);}
  for(int i=0;i<6;i++){
     int k;cin>>k;assert(k>=popcount(q[0][i])+popcount(q[1][i]));req[i]=85-k;}
  assert(cin&&popcount(H)==52&&accumulate(req.begin(),req.end(),0)==264);return true;
}};
struct Task{G q;int lo,hi,id,cap;};
struct Jobs{
 vector<Task> t;
 vector<Row>r;
 Jobs(int n,const Data&db){
    Row p; map<V,vector<array<int,4>>> cache;
    while(int(r.size())<n&&p.read()){
        if(!cache.count(p.req)){
          auto &v=cache[p.req];for(auto &[s,z]:db.spec){
           auto it=db.spec.find(sub(p.req,s));if(it==db.spec.end())continue;
           v.push_back({z.first,z.second,it->second.first,it->second.second});}
        }
        int id=r.size();r.push_back(p);
        for(auto a:cache[p.req])for(int j=0;j<2;j++)
          t.push_back({p.q[j],a[2*j],a[2*j+1],id,21});
    }
 }
};

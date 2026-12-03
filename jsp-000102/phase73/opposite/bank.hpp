#include "engine.hpp"
struct Data{
 Data()=default;
 vector<G>b;map<V,pair<int,int>>spec;
 Data(const char*file){
    V req;for(auto&i:req)cin>>i;assert(cin);
    ifstream f(file);G g;map<V,vector<pair<G,int>>> samples;
    while(f>>g[0]){
       for(int j=1;j<6;j++)f>>g[j];
       int n;f>>n;assert(f);
       samples[spectrum(g)].push_back({g,n});
    }
    set<V> types;for(auto&[s,rows]:samples)types.insert(ordered(s));
    map<V,vector<G>>all;V p{0,1,2,3,4,5};
    vector<Move> moves;
    do{for(int k=0;k<64;k++)moves.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()));
    size_t size=0;
    for(auto&[s,rows]:samples){
        map<V,vector<int>> relevant;
        for(int k=0;k<46080;k+=64){
           V t;for(int j=0;j<6;j++)t[moves[k].p[j]]=s[j];
           if(types.contains(ordered(sub(req,t))))relevant[t].push_back(k);
        }
        for(auto&[t,m]:relevant){
          auto&v=all[t];
          for(auto&[x,n]:rows){
            size_t a=v.size();
            for(int k:m)for(int j=k;j<k+64;j++)v.push_back(moves[j].push(x));
            if(n<46080){
              sort(v.begin()+a,v.end());
              v.erase(unique(v.begin()+a,v.end()),v.end());
            }
            assert((v.size()-a)*720==m.size()*n);
            size+=v.size()-a;
          }
        }
    }
    b.reserve(size);
    for(auto &[p,a]:all){int n=b.size();b.insert(b.end(),a.begin(),a.end());spec[p]={n,b.size()};}
    cerr<<"bank "<<spec.size()<<" "<<size<<endl;
 }
};

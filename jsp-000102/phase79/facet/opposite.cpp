#include "common.hpp"
// Reduce 131 placements by every possible 132 mate. Equal pull-backs
// of the required spectrum are related by a quota-preserving isometry.
int main(int ac,char**av) {
 Data db(av[1]);ifstream f(av[1]);vector<Move>mv;V p={0,1,2,3,4,5};
 do{for(int k=0;k<64;k++)mv.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()));
 map<V,vector<G>> out;map<V,long>all;
 G g;long tests=0,probes=0,keep=0;
 while(f>>g[0]){
   for(int j=1;j<6;j++)f>>g[j];
   int n; f>>n;assert(f);
   auto s=spectrum(g);if(accumulate(s.begin(),s.end(),0)!=131)continue;
   map<V,bool> ok;map<V,vector<G>>v;
   for(int k=0;k<46080;k+=64){
     V q,r;for(int j=0;j<6;j++){int a=mv[k].p[j];q[a]=s[j];r[j]=db.req[a];}
     if(!db.spec.contains(q)) continue;
     all[q]+=n;
     if(!ok.count(r)){
       tests++;
       G h=mv[k].push(g);bool y=false;
       auto [lo,hi]=db.spec.at(sub(db.req,q));
       for(int i=lo;i<hi;i++){
         probes++;if(matching(h,db.b[i],27)<=27){y=true;break;}
       }
       ok[r]=y;keep+=y;
     }
     if(ok[r])for(int j=k;j<k+64;j++)v[q].push_back(mv[j].push(g));
   }
   for(auto&[q,t]:v) {
     int a=t.size();
     if(n!=46080){sort(t.begin(),t.end());t.erase(unique(t.begin(),t.end()),t.end());}
     assert(46080L*t.size()==long(n)*a);
     out[q].insert(out[q].end(),t.begin(),t.end());
   }
 }
 long total=0;
 ofstream o(av[2],ios::binary);
 for(auto [s,r]:db.spec){
  auto [lo,hi]=r;int orig=hi-lo;
  bool low=accumulate(s.begin(),s.end(),0)==131;
  int n=low?out[s].size():orig;
  if(low)assert(720L*orig==all[s]&&n<=orig);
  o.write((char*)s.data(),24);o.write((char*)&n,4);
  if(n)o.write((char*)(low?out[s].data():db.b.data()+lo),24*n);
  total+=n;
 }
 cout<<tests<<" "<<probes<<" "<<keep<<" "<<total<<endl;
}

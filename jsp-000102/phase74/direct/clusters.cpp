#define main previous
#include "../../phase72/mixed/audit.cpp"
#undef main
using Quota=array<int,5>;
map<Quota,array<L,2>> inspect(int mark,const char*path){
 int n;cin>>n;map<G,L> atlas;
 while(n--){
     G g;for(auto&z:g)cin>>z;L size;cin>>size;
     auto r=classify<6>(g);assert(size*r.aut==46080);
     assert(atlas.emplace(r.word,mark==26?size/6:1).second);
 }
 map<Quota,array<L,2>> ans;
 ifstream file(path);assert(file);
 for(int m;file>>m;){
     G core;for(auto&b:core)file>>b;
     G both;both.fill(~0u);Quota q{};L total=0;
     while(m--){
         G g;for(auto&b:g)file>>b;assert(file&&edges(g)==130);legal(g,6);
         assert(g[5]==core[5]&&popcount(g[5])==mark);
         auto key=classify<6>(g).word;assert(atlas.count(key));total+=atlas.at(key);atlas.erase(key);
         for(int i=0;i<5;i++){
             int k=popcount(g[i]);assert((!q[i]||q[i]==k)&&k<25);q[i]=k;
         }
         for(int i=0;i<6;i++)both[i]&=g[i];
     }
     assert(core==both&&edges(core)>=120);
     sort(q.begin(),q.end());auto &v=ans[q];v[0]++;v[1]+=total;
 }
 assert(file.eof()&&atlas.empty());return ans;
}
int main(int ac,char**av){
 auto hi=inspect(25,av[1]);auto lo=inspect(26,av[2]);
 map<Quota,array<L,2>> stats;
 for(auto [x,a]:hi)for(auto [y,b]:lo){
    int p[]={0,1,2,3,4};
    do{
        Quota sum;for(int i=0;i<5;i++)sum[i]=x[i]+y[p[i]];
        sort(sum.begin(),sum.end());auto &s=stats[sum];s[0]+=64*a[0]*b[0];s[1]+=a[1]*b[1];
    }while(next_permutation(p,p+5));
 }
 int n;cin>>n;assert(n==9);
 while(n--){
   Quota q;for(auto&z:q)cin>>z;
   auto [a,b]=stats[q];assert(b%120==0);cout<<a<<" "<<b/120<<endl;
 }
}

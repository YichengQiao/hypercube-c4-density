#define FAR_HELPERS_ONLY
#include "far.cpp"
#include <tuple>
struct Option {Bank f;int m;U forced;};
struct Entry {int cutoff[2]{-1,-1};map<Bank,Option> options[2];};
struct Board {int id;U H;Bank near[2];map<Tiny,Entry> names;vector<pair<Tiny,Tiny>> pairs;};
U mandatory(const Bank& a,const Bank& b,int n){
 Bank mat{};assert(matching(a,b,33,&mat)==n);
 U common[6];int partners[64];fill(partners,partners+64,-1);
 for(int d=0;d<6;d++){
  common[d]=a[d]&b[d];U w=mat[d];
  while(w){int x=countr_zero(w);w&=w-1;int y=x^(1<<d);partners[x]=y;partners[y]=x;}
 }
 U forced=~U(0);
 for(int parity=0;parity<2;parity++){
  U side=0,reached=0,opposite=0;vector<int> queue;
  for(int x=0;x<64;x++)if((popcount((unsigned)x)&1)==parity){
    side|=1ULL<<x;if(partners[x]<0){queue.push_back(x);reached|=1ULL<<x;}
  }
  while(!queue.empty()){
    int x=queue.back();queue.pop_back();
    for(int d=0;d<6;d++){
      int y=x^(1<<d),ev=parity?y:x;
      if(!(common[d]>>ev&1)||(opposite>>y&1))continue;
      opposite|=1ULL<<y;auto z=partners[y];assert(z>=0);
      if(!(reached>>z&1)){reached|=1ULL<<z;queue.push_back(z);}
    }
  }
  U maximum=reached|(~side&~opposite);assert(popcount(maximum)==64-n);forced&=maximum;
 }
 for(U u=forced;u;u&=u-1){
  U z=u&-u;Bank c{};for(int d=0;d<6;d++)c[d]=a[d]&~z&~movebit(z,d);
  // A surviving packing of the same size after deleting z proves z mandatory.
  assert(matching(c,b,n)>=n);
 }
 return forced;
}
int main(int argc,char**argv){
 assert(argc==4);ifstream a(argv[1]),b(argv[2]);ofstream o(argv[3]);vector<Small> atlas;int id;
 while(a>>id){Small q;for(auto& x:q){int z;a>>z;x=z;}atlas.push_back(q);}
 vector<Board> boards;
 while(b>>id){
  Board r{};r.id=id;b>>r.H;
  for(auto& n:r.near)for(int i=0;i<6;i++)b>>n[i];int k;b>>k;
  for(int j=0;j<k;j++){
   Tiny u,v;int m,n;for(auto& x:u)b>>x;for(auto& x:v)b>>x;b>>m>>n;
   auto& e0=r.names[u].cutoff[0];e0=max(e0,43-n);
   auto& e1=r.names[v].cutoff[1];e1=max(e1,43-m);r.pairs.emplace_back(u,v);
  }
  boards.push_back(std::move(r));
 }
 for(auto& raw:atlas){
  Tiny perm{0,1,2,3,4,5};
  do{
   array<int,64> m{};for(int x=1;x<64;x++)m[x]=m[x&(x-1)]|(1<<perm[countr_zero(unsigned(x))]);
   Small g;for(int x=0;x<64;x++)g[m[x]]=m[raw[x]];
   auto f=packed(g);auto p=count6(f);
   vector<tuple<const Bank*,int,map<Bank,Option>*>> act;
   for(auto&r:boards){auto it=r.names.find(p);if(it==r.names.end())continue;
    for(int l=0;l<2;l++)if(it->second.cutoff[l]>=0)act.emplace_back(&r.near[l],it->second.cutoff[l],&it->second.options[l]);}
   if(act.empty())continue;
   for(int t=0;t<64;t++){
    auto word=shift(f,t);
    for(auto [n,target,collect]:act){
      int mu=matching(*n,word,target+1);
      if(mu<=target&&!collect->count(word))collect->emplace(word,Option{word,mu,mandatory(*n,word,mu)});
    }
   }
  }while(next_permutation(perm.begin(),perm.end()));
 }
 for(auto&r:boards){
  long long cart=0;
  for(auto& [u,v]:r.pairs)cart+=r.names[u].options[0].size()*r.names[v].options[1].size();
  o<<"B "<<r.id<<" "<<cart;
  if(cart>3000000){o<<" CAPPED\n";continue;}
  long long joined=0,nearbelow=0,farOK=0,survive=0;int maxCross=-1;vector<pair<Bank,Bank>> residual;
  for(auto&[u,v]:r.pairs)for(auto& [_,left]:r.names[u].options[0])for(auto& [__,right]:r.names[v].options[1]){
   if(left.m+right.m>43)continue;joined++;
   if(matching(left.f,right.f,29)>28)continue;farOK++;
   if(left.m+right.m<43){nearbelow++;survive++;residual.emplace_back(left.f,right.f);continue;}
   U forbidden=~r.H&left.forced&right.forced;
   Bank filtered{};for(int d=0;d<6;d++)filtered[d]=left.f[d]&~forbidden&~movebit(forbidden,d);
   int cap=64-popcount(forbidden)-matching(filtered,right.f,33);maxCross=max(maxCross,cap);
   if(cap>=36){survive++;residual.emplace_back(left.f,right.f);}
  }
  o<<" ALL "<<joined<<" "<<farOK<<" "<<nearbelow<<" "<<maxCross<<" "<<survive<<"\n";
  for(auto& [f0,f1]:residual){o<<"R "<<r.id;for(int i=0;i<6;i++)o<<" "<<f0[i];for(int i=0;i<6;i++)o<<" "<<f1[i];o<<"\n";}
 }
}

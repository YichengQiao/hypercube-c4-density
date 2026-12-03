// Independently price all spin assignments on the 55 physical squares.
// Bit zero always refers to the least vertex number of the factor.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <climits>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;
struct Factor{V var,val;};
int edge(int x,int dir){return 8*(x&~(1<<dir))+dir;}
int charge(int d){return (d-5)*(d-6)/2;}
struct Bucket {int x; V var, penalty;};
struct Extra {V var;vector<V> mins;int index=0;};
#include "plan.hpp"
int main(int argc,char**argv){
 assert(argc==4);long long cap=stoll(argv[1]);
 int n;
 while(cin>>n){
  assert(n==19);
  set<int> sw;for(int i=0,x;i<n;i++){cin>>x;sw.insert(x);}
  auto bit=[&](int x,int y){int i=countr_zero(unsigned(x^y));return (popcount(unsigned(x&((1<<i)-1)))%2)^int(sw.contains(edge(x,i)));};
  map<int,set<int>> near;
  int nadd;cin>>nadd;
  for(int i=0;i<nadd;i++){int x,k;cin>>x>>k;for(int j=0,y;j<k;j++){cin>>y;assert(has_single_bit(unsigned(x^y)));near[x].insert(y);}}
  vector<Factor> pool;set<int> active;
  for(int x=0;x<256;x++)for(int i=0;i<8;i++)for(int j=0;j<i;j++)if((x&(1<<i|1<<j))==0){
   array<int,4> plane{x,x^(1<<j),x^(1<<j)^(1<<i),x^(1<<i)};int parity=0;
   for(int k=0;k<4;k++)parity^=bit(plane[k],plane[(k+1)%4]);
   if(parity)continue;
   Factor f;f.var={plane[0],plane[1],plane[3],plane[2]};assert(is_sorted(f.var.begin(),f.var.end()));
   for(int k=0;k<4;k++){int u=plane[k],v=plane[(k+1)%4];near[u].insert(v);near[v].insert(u);active.insert(u);}
   for(int mask=0;mask<16;mask++){
    int sides=0;
    for(int k=0;k<4;k++){int u=plane[k],v=plane[(k+1)%4];int a=find(f.var.begin(),f.var.end(),u)-f.var.begin(),b=find(f.var.begin(),f.var.end(),v)-f.var.begin();
     sides|=((mask>>a^mask>>b^bit(u,v))&1)<<k;}
    f.val.push_back(sides==15?-500:sides==0?1:(sides==5||sides==10)?-1:0);
   }
   pool.push_back(move(f));
  }
  assert(pool.size()==55);
  auto fitted=choose_plan(pool,near,active,stoi(argv[2]),stoi(argv[3])); if(fitted.merit<0){cout<<"x\n"; continue;} near=fitted.near;
if(getenv("CUBE48_EMIT_PLAN")){cout<<19;for(int e:sw)cout<<" "<<e;cout<<" "<<fitted.order.size();for(int x:fitted.order)cout<<" "<<x;for(int x:active){cout<<" "<<x<<" "<<near[x].size();for(int y:near[x])cout<<" "<<y;}cout<<"\n";continue;}
  for(auto &[x,Y]:near){
   if(Y.size()<4)continue;
   assert(active.contains(x));Factor f;set<int> z=Y;z.insert(x);f.var.assign(z.begin(),z.end());
   int h=Y.size(),a=find(f.var.begin(),f.var.end(),x)-f.var.begin();
   for(int m=0;m<1<<f.var.size();m++){
    int red=0;
    for(int y:Y){assert(active.contains(y));int b=find(f.var.begin(),f.var.end(),y)-f.var.begin();red+=(m>>a^m>>b^bit(x,y))&1;}
    int best=50;for(int d=red;d<=red+8-h;d++)best=min(best,charge(d));f.val.push_back(-best);
   }
   pool.push_back(move(f));
  }
  vector<Bucket> B;V order; const auto active0=active; int nv=fitted.order.size();assert(nv==int(active.size()));int width=0;
  for(int j=0,x;j<nv;j++){
   x=fitted.order[j];order.push_back(x);assert(active.erase(x));set<int> joined;vector<Factor> terms,rest;
   for(auto &f:pool){if(binary_search(f.var.begin(),f.var.end(),x)){joined.insert(f.var.begin(),f.var.end());terms.push_back(move(f));}else rest.push_back(move(f));}
   V vars(joined.begin(),joined.end());int b=find(vars.begin(),vars.end(),x)-vars.begin();
   width=max(width,int(vars.size())-1);assert(width<=22 && joined.contains(x));
   V accum(1<<vars.size());
   for(auto&f:terms){
    V lift(vars.size());for(int i=0;i<int(f.var.size());i++)lift[lower_bound(vars.begin(),vars.end(),f.var[i])-vars.begin()]=1<<i;
    V projected(accum.size());for(int i=0;i<int(accum.size());i++){
      if(i)projected[i]=projected[i&(i-1)]|lift[countr_zero(unsigned(i))];
      accum[i]+=f.val[projected[i]];}
   }
   joined.erase(x);Factor result;result.var.assign(joined.begin(),joined.end());
   int k=1<<b;for(int i=0;i<int(accum.size());i++)if((i&k)==0)result.val.push_back(max(accum[i],accum[i|k]));
   V penalty(accum.size());
   for(int m=0;m<int(accum.size());m++){
    int projection=((m>>(b+1))<<b)|(m&((1<<b)-1));
    penalty[m]=result.val[projection]-accum[m];assert(penalty[m]>=0);
   }
   B.push_back({x,vars,move(penalty)});rest.push_back(move(result));pool=move(rest);
  }
  int answer=0;for(auto&f:pool){assert(f.var.empty()&&f.val.size()==1);answer+=f.val[0];}

  reverse(B.begin(),B.end());reverse(order.begin(),order.end());

  // The elimination penalties are nonnegative functions of bucket bits.
  // Any topological order makes an equally valid prefix enumeration.
  set<int> solved;
  int tweak=atoi(getenv("TWEAK"));
  if(tweak>=0)for(int k=0;k<nv;k++){
    int pos=-1,best=INT_MIN;
    for(int j=k;j<nv;j++){
       auto &s=B[j];bool ok=true;
       for(int y:s.var)if(y!=s.x&&!solved.contains(y))ok=false;
       if(!ok)continue;
       int same=0,count=0,merit=0;
       for(int d=0;d<8;d++){
         int y=s.x^(1<<d);same+=solved.contains(y);
         count+=active0.contains(y); if(!solved.contains(y))continue;
         for(int u=0;u<8;u++)merit+=solved.contains(y^(1<<u));
       }
       int weight=tweak==0?merit:tweak==1?10*count+same:tweak==2?-s.x:
         tweak==3?s.x:tweak==4?1000*same+merit:
         int((s.x*2654435761U)^(tweak*2654435761U));
       if(pos==-1||weight>best)best=weight,pos=j;
    }
    assert(pos>=0);swap(B[k],B[pos]);swap(order[k],order[pos]);
    solved.insert(order[k]);
  }
  array<int,256> rank;rank.fill(300);for(int i=0;i<nv;i++)rank[order[i]]=i;
  array<int,256> spin{};vector<Extra> extra;vector<vector<pair<int,int>>> at(nv);
  for(int x=0;x<256;x++){
   V N;for(int j=0;j<8;j++)if(active0.contains(x^(1<<j)))N.push_back(x^(1<<j));
   if(N.size()<4)continue;
   const bool actual=active0.contains(x);
   V vars=N;if(actual)vars.push_back(x);
   sort(vars.begin(),vars.end(),[&](int a,int b){return rank[a]<rank[b];});
   int nvar=vars.size();
   auto minimumcharge=[&](int r,int h){int z=99;for(int d=r;d<=r+8-h;d++)z=min(z,charge(d));return z;};
   V last(1<<nvar);int largest=0;
   for(int m=0;m<int(last.size());m++){
    int state[256]{};for(int i=0;i<nvar;i++)state[vars[i]]=(m>>i)&1;
    auto counts=[&](const auto& n){int reds=0;for(int y:n)reds+=state[x]^state[y]^bit(x,y);return reds;};
    int r=counts(N),h=N.size();int fine=minimumcharge(r,h);
    if(!actual)fine=min(fine,minimumcharge(h-r,h));
    int coarse=actual?minimumcharge(counts(near[x]),near[x].size()):0;
    last[m]=fine-coarse;assert(last[m]>=0);largest=max(largest,last[m]);
   }
   if(!largest)continue;
   vector<V> mins(nvar+1);mins[nvar]=move(last);
   for(int n=nvar-1;n>=0;n--){mins[n].resize(1<<n);for(int k=0;k<1<<n;k++)mins[n][k]=min(mins[n+1][k],mins[n+1][k+(1<<n)]);}
   int eid=extra.size();for(int i=0;i<nvar;i++)at[rank[vars[i]]].push_back({eid,i});
   extra.push_back({vars,move(mins)});
  }
  long long nodes=0,leaves=0;int depth=0;
  auto search=[&](auto&&self,int d,int credit)->void{
   if(credit<0||leaves||nodes>=cap)return;
   nodes++;depth=max(depth,d);if(d==nv){leaves++;return;}
   const Bucket& bucket=B[d];int x=order[d];assert(bucket.x==x);
   int address=0,xbit=-1;for(int i=0;i<int(bucket.var.size());i++){int y=bucket.var[i];
     if(y==x)xbit=i;else{assert(rank[y]<d);address|=spin[y]<<i;}}
   for(int val=0;val<(d==0?1:2);val++){
    spin[x]=val;int cost=bucket.penalty[address|(val<<xbit)];if(cost>credit)continue;
    for(auto [i,b]:at[d]){auto& e=extra[i];int k=e.index; e.index|=val<<b;cost+=e.mins[b+1][e.index]-e.mins[b][k];}
    self(self,d+1,credit-cost);
    if(leaves||nodes>=cap)return;
    for(auto [i,b]:at[d])extra[i].index&=~(1<<b);
   }
  };
  int baseline=0;for(auto&e:extra)baseline+=e.mins[0][0];
  search(search,0,answer-1-baseline);
  cout<<answer<<" "<<width<<" "<<extra.size()<<" "<<baseline<<" "<<nodes<<" "<<depth<<" "<<leaves<<" "<<(leaves==0&&nodes<cap)<<"\n";
 }
}

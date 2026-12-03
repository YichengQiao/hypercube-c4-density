// Emit remaining labels after all adjacent tight-chamber constraints.
struct States{
 vector<vector<int>>ids;
 vector<int>cost;
 G g;Graph F;
 vector<U> exposed;
 States(G f):ids(21),g(f),F(graph(f)){
  int n=obs.size();
  exposed.assign(n,0);cost.resize(n);
  for(int i=0;i<n;i++){cost[i]=32-bound(F,gr[i]);ids[col[i]].push_back(i);}
  for(auto&v:ids)stable_sort(v.begin(),v.end(),[&](int i,int j){return cost[i]<cost[j];});
 }
 U forced(int i){
    if(!exposed[i]){
       gr.push_back(F);
       auto t=Link(i,gr.size()-1).match(0);
       assert(32-t.cap==cost[i]);exposed[i]=t.force;
       gr.pop_back();
    }
    return exposed[i];
 }
};
long compares=0,capped=0,forcedtest=0;
struct Price{
 States &a,&b;U far;
 map<array<int,3>,int>cache;
 int lower(int x,int y,int cutoff,int budget){
    auto &u=a.ids[x],&v=b.ids[y];
    int &ret=cache[{x,y,cutoff}];
    if(ret==0)ret=a.cost[u.front()]+b.cost[v.front()];
    if(ret<0)return -ret;
    if(ret>budget)return ret;
    long trials=0;
    for(;ret<=budget;ret++){
       for(int i:u){
          int m=ret-a.cost[i];
          if(b.cost[v.front()]>m)break;
          for(int j:v){
             if(b.cost[j]>m)break;
             compares++;
             if(++trials==20000){capped++;ret=-ret;return -ret;}
             if(rank_(i,j)<cutoff)continue;
             if(b.cost[j]==m){
                U ban=far&a.forced(i)&b.forced(j);
                if(ban){forcedtest++;if(Link(i,j).match(ban).cap<cutoff)continue;}
             }
             ret=-ret;return -ret;
          }
       }
    }
    return ret;
 }
};
int main(){
 V p{0,1,2,3,4};do{for(int k=0;k<32;k++)ops.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()-1));
 gap=0;for(U h=1;h<65536;h++)if(popcount(h)>=2&&popcount(h)<=4)lessChart(h);
 for(G g:small)push(g);build();
 map<V,int>q;
 for(unsigned i=0;i<obs.size();i++)q[cols[i]]=col[i];
 int nb;
 cin>>nb;vector<int>to;
 for(int i=0;i<nb;i++){
    V v;for(auto&s:v)cin>>s;
    to.push_back(q.count(v)?q.at(v):-1);
 }
 map<G,States>state;
 for(int id;cin>>id;){
   States *st[4];
   for(auto&t:st){
      G f;for(auto&i:f)cin>>i;
      t=&state.try_emplace(f,f).first->second;
   }
   vector<Price>prices;
   int A[4]={0,2,0,1},B[4]={1,3,2,3};
   for(int i=0;i<4;i++){
      U w,z=0;cin>>w;
      for(int j=0;j<32;j++)if(w>>xx(j)&1)z|=1u<<j;
      prices.push_back({*st[A[i]],*st[B[i]],z,{}});
   }
   int n;cin>>n;int survive[3]={};
   long c0=compares,k0=capped,f0=forcedtest;
   cout<<id;
   while(n--){
       int row,q[4],L[4],need[4],tight=0,T=0;
       cin>>row;
       for(auto&i:q){int x;cin>>x;i=to[x];tight+=i>=0;}
       for(auto&i:L)cin>>i,T+=i;
       for(auto&i:need)cin>>i;
       bool reject=false;
       for(int j=0;j<4;j++){
            int x=A[j],y=B[j];if(q[x]<0||q[y]<0)continue;
            int b=43-T+L[x]+L[y];
            if(prices[j].lower(q[x],q[y],need[j],b)>b){reject=true;break;}
       }
       if(!reject){survive[tight-1]++;cout<<" "<<row;}
   }
   cout<<endl;
   cerr<<id<<" "<<survive[1]<<" "<<survive[2]<<" "<<compares-c0<<" "<<capped-k0<<" "<<forcedtest-f0<<endl;
 }
}

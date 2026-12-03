// Maximize |far| + |joining set| for a fixed Q3 or Q4 near layer.
#define main old_capacity_entry
#include "../../phase63/localproof/maxima.cpp"
#undef main
#include <unordered_map>
#include <array>
#include <numeric>
#include <queue>
using namespace std;
using U=uint32_t;
int main(int argc,char** argv){
 if(argc!=2)return 2;int d=stoi(argv[1]);Cube c(d);int n=1<<d;auto& es=c.edges;
 vector<vector<int>> gens;for(int i=0;i<d;i++){
    vector<int> q;for(auto [x,y]:es){
      auto X=[&](int v){if(i==d-1)return v^1;return ((v>>i^v>>(i+1))&1)?v^(3<<i):v;};
      int a=X(x),b=X(y);if(a>b)swap(a,b);
      q.push_back(find(es.begin(),es.end(),pair<int,int>(a,b))-es.begin());}
    gens.push_back(q);
 }
 unordered_map<U,int> price;
 for(U w;cin>>w;){
   if(!price.count(w)){
     int best=0;
     for(U f:c.maximal){
       int upper=card(f)+n;
       if(upper<=best)continue;
       int adj[16]={},mate[16];fill(mate,mate+n,-1);
       for(U v=w&f;v;v&=v-1){
          auto [x,y]=es[countr_zero(v)];if(popcount((unsigned)x)&1)swap(x,y);adj[x]|=1<<y;
       }
       int match=0;
       for(int a=0;a<n&&upper-match>best;a++)if(adj[a]){
         int visited=0;
         auto dfs=[&](auto&& self,int x)->bool{for(int t=adj[x]&~visited;t;t&=t-1){
           int y=countr_zero((unsigned)t);if(visited>>y&1)continue;visited|=1<<y;
           if(mate[y]<0||self(self,mate[y])){mate[y]=x;return true;}}
           return false;};
         match+=dfs(dfs,a);
       }
       best=max(best,upper-match);
     }
     vector<U> queue{w};price[w]=best;
     for(size_t i=0;i<queue.size();i++)for(auto& g:gens){U h=0;for(U t=queue[i];t;t&=t-1)h|=U(1)<<g[countr_zero(t)];
       if(price.emplace(h,best).second)queue.push_back(h);}
   }
   cout<<w<<' '<<price[w]<<'\n';
 }
}

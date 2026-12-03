#include "common.h"
#include "match.h"
using Side=tuple<G,G,uint32_t>;
set<S> allow={{40,40,40,44,44},{40,40,42,42,44},{40,42,42,42,42}};
using List=vector<uint32_t>;
List sets(G x,G y,int k){
 List r;
 auto go=[&](auto& go,uint32_t kept,uint32_t avail,int free)->void{
   if(!free){r.push_back(kept);return;}
   if(N(avail)<free)return;
   int u=__builtin_ctz(avail);
   avail^=1u<<u;
   go(go,kept,avail,free);
   for(int j=0;j<5;j++)if((x[j]&y[j])>>del(u,j)&1) avail &= ~(1u<<(u^(1<<j)));
   go(go,kept|(1u<<u),avail,free-1);
 };
 go(go,0,~0u,k);return r;
}
int main(int argc,char **argv){
 init();boot();
 ifstream A(argv[1]),B(argv[2]),D(argv[3]);
 vector<G> roots;
 map<S,set<G>> last;
 for(int k;A>>k;){
    G x;for(auto &i:x)A>>i;
    roots.push_back(x);
 }
 for(int k;D>>k;){
    G x;for(auto &i:x)D>>i;
    for(auto &m:maps){auto y=m(x);last[spec(y)].insert(y);}
 }
 int size=0;for(auto &t:last)size+=t.second.size();
 assert(size==10160);
 map<int,array<long,5>> sum;
 for(int a,k;B>>a>>k;){
    G x=roots[a],y;for(auto &i:y)B>>i;
    assert(n(x)==k&&n(y)+k==105&&matching(x,y,~0u)<=7);
    auto& cnt=sum[k];cnt[0]++;
    map<S,vector<pair<G,List>>> accepted;
    set<S> used;List masks=sets(x,y,25);assert(masks.size()>0);
    for(auto [t,b,u]:extend(x)){
       if(t!=132||n(b)!=56)continue;
       cnt[1]++;
       S base=spec(x)+spec(y)+spec(b);
       for(auto &[q,rows]:last){
          S target=base+q;
          for(int &i:target)i=85-i;
          sort(target.begin(),target.end());
          if(!allow.count(target))continue;
          if(used.insert(q).second){
              cnt[2]+=rows.size();
              for(auto c:rows)if(test(y,c,63-k)){
                 cnt[3]++;accepted[q].emplace_back(c,sets(y,c,k-31));
              }
          }
          for(auto &[c,cross]:accepted[q])for(uint32_t v:cross)for(uint32_t m:masks){
             auto pos=~(m&v&u);
             if(N(pos)-matching(b,c,pos)<11)continue;
             cnt[4]++;
             cout<<"rec";
             for(G g:{x,y,b,c})for(auto z:g)cout<<" "<<z;
             cout<<" "<<m<<" "<<u<<" "<<v<<" "<<pos<<"\n";
          }
       }
    }
 }
 for(auto [k,t]:sum){cout<<k;for(auto j:t)cout<<" "<<j;cout<<"\n";}
}

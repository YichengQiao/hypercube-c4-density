using namespace columns;
using Graph6=array<U,6>;
using P6=array<int,6>;
using Transform=array<int,64>;
pair<vector<W>,int> joins(Q const&c){
 int alpha=eval(c,0,0,false).n;
 assert(alpha>=37 && alpha<=39);
 vector<W>found;
 auto go=[&](auto&&rec,W chosen,W rem)->void{
    int need=37-popcount(chosen);
    if(!need){found.push_back(chosen);return;}
    auto [n,forced]=eval(c,~rem,need,true);
    if(n<need)return;
    if(n==need&&forced){
       W d=forced;
       for(W w=forced;w;w&=w-1)d|=c[countr_zero(w)];
       return rec(rec,chosen|forced,rem&~d);
    }
    int i=countr_zero(rem);W w=bit(i);
    rec(rec,chosen|w,rem&~(w|c[i]));rec(rec,chosen,rem^w);
 };
 go(go,0,~W(0));
 sort(begin(found),end(found));
 assert(!found.empty()&&adjacent_find(begin(found),end(found))==end(found));
 return {found,alpha};
}
Graph6 moveGraph(Graph6 g,Transform const&t){
 Graph6 z{};
 for(int i=0;i<6;i++){
    int j=countr_zero(U(t[0]^t[1<<i]));
    for(U u=g[i];u;u&=u-1)z[j]|=1u<<erase(t[site(countr_zero(u),i)],j);
 }
 return z;
}
int even(Graph6 g){
 auto f=[&](int i,int x){return g[i]>>erase(x,i)&1;};
 int n=0;
 for(int x=0;x<64;x++)for(int i=0;i<6;i++)if(!(x>>i&1))
   for(int j=0;j<i;j++)if(!(x>>j&1)){
      int k=f(i,x)+f(i,x^(1<<j))+f(j,x)+f(j,x^(1<<i));
      assert(k<4);n+=k%2==0;
   }
 return n;
}
P6 qvec(Graph6 const &g){P6 z{};for(int i=0;i<6;i++)z[i]=popcount(g[i]);return z;}
vector<Transform> autom(Graph6 g,P6 q){
 auto r=qvec(g);vector<Transform>v;
 P6 p={0,1,2,3,4,5};
 do{
    bool ok=true;for(int j=0;j<6;j++)if(r[j]!=r[p[j]]||q[j]!=q[p[j]])ok=false;
    if(!ok)continue;
    Transform t{};
    for(int y=0;y<64;y++){
       t[0]=y;for(int x=1;x<64;x++)t[x]=t[x&(x-1)]^(1<<p[countr_zero(U(x))]);
       if(moveGraph(g,t)==g)v.push_back(t);
    }
 }while(next_permutation(begin(p),end(p)));
 return v;
}
W applyMap(W r,const Transform&t){
 W k=0;
 for(W w=r;w;w&=w-1)k|=bit(t[countr_zero(w)]);
 return k;
}
int main(){
 for(int x=0;x<64;x++)if(!(popcount(U(x))&1))parity|=bit(x);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 map<pair<Graph6,P6>,vector<Transform>>cache;
 long id=-1,total=0;
 Graph6 a,b;
 while(cin.read((char*)&a,24)){
   cin.read((char*)&b,24);assert(cin);
   id++;
   auto &trans=cache[{a,qvec(b)}];
   if(trans.empty())trans=autom(a,qvec(b));
   bool first=true;
   vector<const Transform*>use;
   for(auto&t:trans){
      auto u=moveGraph(b,t);if(u<b)first=false;
      if(u==b)use.push_back(&t);
   }
   if(!first)continue;
   assert(!use.empty());total+=trans.size()/use.size();
   auto [all,alpha]=joins(capgraph(toGraph(a),toGraph(b)));
   cout<<id<<" "<<trans.size()<<" "<<use.size()<<" "<<alpha<<" "<<even(a)<<" "<<even(b)<<" "<<all.size();
   for(W j:all){
      bool yes=true;for(auto t:use)if(applyMap(j,*t)<j)yes=false;
      if(yes)cout<<" "<<j;
   }
   cout<<"\n";
 }
 assert(id+1==total);
}

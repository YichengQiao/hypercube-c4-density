// Independent enumeration by odd endpoints. The tested stream uses even endpoints.
#include "common.hpp"
long work=0;
bool viable(G g){
 if(greedy<0,2,4,1,3,5>(g)>27 || greedy<3,1,5,0,2,4>(g)>27 ||
    greedy<5,4,3,2,1,0>(g)>27 || greedy<0,1,2,3,4,5>(g)>27)return false;
 ++work; return popcount(Graph(g).exposed(~W(0),27))>=10;
}
int main(int ac,char**av){
 Data a(av[1]);
 set<G> all(a.b.begin(),a.b.end());assert(all.size()==a.b.size());
 long expected=0,roots=0,checked=0,pop=0;
 vector<Move> m;for(int t=0;t<64;t++)m.emplace_back(V{0,1,2,3,4,5},t);
 for(auto [s,r]:a.spec){
   V t=sub(a.req,s);auto [l,h]=a.spec.at(t);
   pop+=long(h-l)*(r.second-r.first);
   if(s<t)continue;
   set<G> left(a.b.begin()+r.first,a.b.begin()+r.second);
   while(!left.empty()){
      G x=*left.rbegin();set<G> orbit;
      G slot{};
      for(int d=0;d<6;d++)for(int b=0;b<32;b++)if(x[d]>>(odd(d,b)&31)&1)slot[d]|=1u<<b;
      assert(base.push(slot)==x);
      for(auto&f:m)orbit.insert(f.push(slot));
      for(G y:orbit)assert(left.erase(y)==1);
      ++roots;
      for(int j=l;j<h;j++){
         ++checked;
         if(viable(joint(x,a.b[j])))expected+=orbit.size()*(s==t?1:2);
      }
   }
 }
 // Membership + uniqueness + cardinality give equality, including the order.
 ifstream f(av[2],ios::binary);
 auto get=[&](auto&v){f.read((char*)&v,sizeof v);assert(f);};
 V q;get(q);for(int i=0;i<6;i++)assert(q[i]+a.req[i]==85);
 int n;get(n);assert(n>=0&&n<=int(all.size()));
 vector<G> rows(n);vector<pair<int,int>> pairs;
 for(int i=0;i<n;i++){
    G raw;get(raw);
    for(U z=0;z<64;z++)if(popcount(z)%2==0)
       for(int d=0;d<6;d++)if(raw[d]>>(z/2)&1)rows[i][d]|=1u<<((z^(1<<d))%32);
    assert(all.erase(rows[i])==1);
    int k;get(k);assert(k>0);
    int prev=-1;while(k--){int j;get(j);assert(prev<j&&j<n);prev=j;pairs.emplace_back(i,j);}
 }
 assert(f.peek()==EOF&&long(pairs.size())==expected);
 for(auto [i,j]:pairs){
    assert(spectrum(rows[j])==sub(a.req,spectrum(rows[i])));
    assert(viable(joint(rows[i],rows[j])));
 }
 cout<<pop<<" "<<roots<<" "<<checked<<" "<<work<<" "<<n<<" "<<expected<<endl;
}

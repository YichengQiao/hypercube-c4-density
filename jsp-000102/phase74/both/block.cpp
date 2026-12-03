using W=uint64_t;
struct Input{
 G s;Q q;A adj;
 vector<pair<int,int>> add;
 W marks;
 Input(G g):s(g),adj(graph(g)),add(candidates(g)),marks(0){
    for(int i=0;i<5;i++)q[i]=popcount(g[i]);
    for(auto [d,x]:add)for(int y:{x,x^(1<<d)})marks|=1ull<<( (y&31) | ((popcount(U(y))&1)<<5));
 }
};
int main(){
 array<int,6>p{0,1,2,3,4,5};vector<Move>acts;
 do{for(int t=0;t<64;t++)acts.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 Seeds lo,hi;lo.get(26,acts);hi.get(25,acts);
 int n;cin>>n;set<Q>allow;
 while(n--){Q q;for(auto&i:q)cin>>i;allow.insert(q);}
 map<Q,vector<Input>>top;
 for(auto g:hi.data){Input a(g);top[a.q].push_back(a);}
 for(auto g:lo.data){
    set<G>seen;map<Q,vector<Input>>bots;
    for(auto&t:acts){
       G x=t.apply(g);if(!seen.insert(x).second)continue;
       Input a(x);bots[a.q].push_back(a);
    }
    array<long,8>ct[2]={};
    for(auto&[l,bs]:bots)for(auto&[r,ts]:top){
       Q z;for(int i=0;i<5;i++)z[i]=l[i]+r[i];
       sort(z.begin(),z.end());if(!allow.count(z))continue;
       for(auto&b:bs)for(auto&t:ts){
          auto&v=ct[!t.add.empty()];v[0]++;
          bool ok=true;
          for(auto [d,u]:b.add)if(!bit(t.s,d,u))ok=false;
          for(auto [d,u]:t.add)if(!bit(b.s,d,u))ok=false;
          if(!ok)continue;
          v[1]++;
          int a=rank27(t.adj,b.adj);if(a>27)continue;
          v[2]++;
          W required=b.marks|t.marks,forbidden=0;
          A links{};
          for(int i=0;i<32;i++){
              U m=t.adj[i]&b.adj[i];links[i]=m;
              if(required>>i&1)forbidden|=W(m)<<32;
              if((required>>32)&m)forbidden|=1ull<<i;
          }
          if(forbidden&required)continue;v[3]++;
          W drop=required|forbidden;
          for(int i=0;i<32;i++){if(drop>>i&1)links[i]=0;links[i]&=~U(drop>>32);}
          int cost=rank27(links,links)+popcount(forbidden);
          if(cost>27)continue;
          assert(cost>=25);v[4]++;v[5+cost-25]++;
       }
    }
    for(auto v:ct)for(long n:v)cout<<n<<" ";cout<<endl;
 }
}

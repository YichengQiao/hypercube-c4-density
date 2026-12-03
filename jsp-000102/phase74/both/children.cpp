struct Match {
 U free=~0u,Lfree=~0u;
 int n=0,to[32],from[32];
 Match(A const&a,int stop=32){
    U bad=0;
    for(int i=0;i<32;i++){
       U t=a[i]&free;
       if(t){int j=countr_zero(t);from[j]=i;free^=1u<<j;if(++n>stop)return;}
       else bad|=1u<<i;
    }
    auto aug=[&](auto&self,U&vis,int i)->bool{
       if(U t=a[i]&free){int j=countr_zero(t);free^=1u<<j;from[j]=i;return true;}
       while(U t=a[i]&~vis){int j=countr_zero(t);vis|=1u<<j;if(self(self,vis,from[j])){from[j]=i;return true;}}
       return false;
    };
    for(;bad;bad&=bad-1){U vis=0;if(aug(aug,vis,countr_zero(bad))&&++n>stop)return;}
    for(U j=~free;j;j&=j-1){int k=countr_zero(j);to[from[k]]=k;Lfree^=1u<<from[k];}
 }
 // All maximum independent sets include any unmatched left or right
 // vertex, hence also every alternatingly reachable vertex on that side.
 W core(A const&a){
   U x=Lfree,y=free;
   for(U z=x;z;){
      int i=countr_zero(z);z&=z-1;
      for(U v=a[i];v;v&=v-1){
         assert(!(v&free));U b=1u<<from[countr_zero(v)];z|=b&~x;x|=b;
      }
   }
   U active=~Lfree;
   while(true){
      U before=y;
      for(U v=active;v;v&=v-1){int i=countr_zero(v);if(a[i]&y){y|=1u<<to[i];active^=1u<<i;}}
      if(y==before)break;
   }
   return W(x)|(W(y)<<32);
 }
 U essential(A const&a){
   // A maximum matching is already known. Detect matched edges on
   // alternating cycles and on equal-size alternating open paths.
   U T[32]={},flags=0;
   W c=core(a);
   for(U v=~Lfree;v;v&=v-1){
      int i=countr_zero(v);if(c>>i&1 || c>>(32+to[i])&1)continue;
      flags|=1u<<i;
      for(U h=a[i]&~(free|(1u<<to[i]));h;h&=h-1)
         T[i]|=1u<<from[countr_zero(h)];
   }
   for(U r=flags;r;r&=r-1){
      int k=countr_zero(r);
      for(U v=flags;v;v&=v-1){int i=countr_zero(v);if(T[i]>>k&1)T[i]|=T[k];}
   }
   for(U v=flags;v;v&=v-1){int i=countr_zero(v);if(T[i]>>i&1)flags^=1u<<i;}
   return flags;
 }
};
int perm(int x){return (x&31)|((popcount(U(x))&1)<<5);}
W physical(W w){W q=0;for(;w;w&=w-1)q|=1ull<<perm(countr_zero(w));return q;}
W require(G s,G t){
 W z=0;
 for(auto [i,x]:candidates(s)){
   if(!bit(t,i,x))return ~0ull;
   z|=(1ull<<perm(x))|(1ull<<perm(x^(1<<i)));
 }
 return z;
}
pair<int,W> compute(A a,W need,int cap){
   W forbidden=0;
   for(int i=0;i<32;i++){
      if(need>>i&1)forbidden|=W(a[i])<<32;
      if((need>>32)&a[i])forbidden|=1ull<<i;
   }
   if(forbidden&need)return {99,0};
   int base=popcount(forbidden);W drop=forbidden|need;
   for(int i=0;i<32;i++){if(drop>>i&1)a[i]=0;else a[i]&=~U(drop>>32);}
   Match sol(a,cap-base);
   int z=base+sol.n;
   if(z==cap&&cap==27)need|=sol.core(a)&~drop;
   return {z,need};
}
struct E{
 int l,r,d,k;W need;
 E(int x,int y):l(x),r(y),d(countr_zero(U(l^r))),k(slot(perm(l),d)),need((1ull<<l)|(1ull<<(32+r))){}
};
int main(int argc,char**argv){
 assert(argc==5);int u=atoi(argv[1]),v=atoi(argv[2]);
 int t=u+v,limit=atoi(argv[4]);
 array<int,6>p{0,1,2,3,4,5};vector<Move>acts;
 do{for(int j=0;j<64;j++)acts.emplace_back(p,j);}while(next_permutation(p.begin(),p.end()-1));
 vector<G>lo,hi;
 for(int s:{26,25}){
    int n;cin>>n;while(n--){
       G g;int z;for(auto&j:g)cin>>j;cin>>z;
       array<int,6>p{0,1,2,3,4,5};int k=0;while(popcount(g[k])!=s)k++;
       swap(p[k],p[5]);g=Move(p,0).apply(g);assert(candidates(g).empty());
       (s==26?lo:hi).push_back(g);
    }
 }
 map<Q,int>qs;int n;cin>>n;for(int j=0;j<n;j++){Q q;for(int&i:q)cin>>i;qs[q]=j;}
 map<Q,array<array<int,6>,6>>tab;vector<array<long,41>>ct(n);
 ifstream f(argv[3],ios::binary);assert(f);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int cnt=0;Row row;vector<E>opts;
 while(cnt<limit&&f.read((char*)&row,8)){
   cnt++;
   auto [i,j,k,r]=row;G x=lo[i],y=acts[k].apply(hi[j]);
   G z;for(int d=0;d<6;d++)z[d]=x[d]&y[d];
   A links=graph(z);Match sol(links);assert(sol.n==r);
   Q q;for(int d=0;d<5;d++)q[d]=popcount(x[d])+popcount(y[d]);
   if(!tab.contains(q)){
       auto&M=tab[q];
       for(int a=0;a<=5;a++)for(int b=0;b<=5;b++){
          Q s=q;if(a<5)s[a]--;if(b<5)s[b]--;
          sort(s.begin(),s.end());M[a][b]=qs.count(s)?qs.at(s):-1;
       }
   }
   auto const&M=tab.at(q);
   auto emit=[&](int id,G xx,G yy,int c,W core){
       assert(id>=0&&c>=25&&c<=27&&popcount(core)<=37);
       ct[id][c-25]++;ct[id][3+popcount(core)]++;
       print(cout,xx,yy,physical(core));
   };
   if(!t){emit(M[5][5],x,y,r,r==27?sol.core(links):0);continue;}
   opts.clear();bool tight=r==27+t;
   U good=tight?sol.essential(links):~0u;
   for(U s=good;s;s&=s-1){
       int l=countr_zero(s);
       for(U a=(tight?(1u<<sol.to[l]):links[l])&~(1u<<l);a;a&=a-1){
          E e(l,countr_zero(a));
          if(t==1&&M[e.d][5]<0)continue;
          if(!tight&&t==2){
             A sub=links;sub[l]^=1u<<e.r;
             if(compute(sub,e.need,28).first>28)continue;
          }
          opts.push_back(e);
       }
   }
   for(auto e:opts)for(int a=0;a<(t==2?int(opts.size()):1);a++){
      E h=t==2?opts[a]:e;int id=M[e.d][t==2?h.d:5];
      if(id<0||(t==2&&e.need==h.need))continue;
      A sub=links;sub[e.l]^=1u<<e.r;if(t==2)sub[h.l]^=1u<<h.r;
      W mandatory=e.need|h.need;auto [n,w]=compute(sub,mandatory,27);if(n>27)continue;
      G xx=x,yy=y;
      if(u)xx[e.d]^=1u<<e.k;
      if(v)yy[h.d]^=1u<<h.k;
      W req=(u?require(xx,yy):0)|(v?require(yy,xx):0);
      if(req==~0ull)continue;
      assert(!(mandatory&~req));
      if(req!=mandatory){tie(n,w)=compute(sub,req,27);if(n>27)continue;}
      emit(id,xx,yy,n,w);
   }
 }
 assert(cnt==limit||f.eof());
 cerr<<cnt<<endl;
 for(auto [q,id]:qs){for(auto d:q)cerr<<d<<" ";for(long n:ct[id])cerr<<n<<" ";cerr<<"\n";}
}

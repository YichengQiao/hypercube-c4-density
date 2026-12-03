using W7=uint64_t;
int number(G g){int m=0;for(W k:g)m+=popcount(k);return m;}
int cover(G a,G b){
    vector<pair<int,int>>e;
    for(int d=0;d<7;d++)for(W k=a[d]&~b[d];k;k&=k-1){
        int i=countr_zero(k),x=i+((i>>d)<<d);e.emplace_back(x,x+(1<<d));
    }
    bool taken[128]={};
    auto dfs=[&](auto &self,int steps)->int{
        for(auto[x,y]:e)if(!(taken[x]||taken[y])){
            if(steps==4)return 5;
            taken[x]=true;int l=self(self,steps+1);taken[x]=false;
            taken[y]=true;int r=self(self,steps+1);taken[y]=false;
            return min(l,r);
        }
        return steps;
    };
    int r=dfs(dfs,0);assert(r<=4);return r;
}
struct D{
  G a;map<int,vector<pair<G,int>>> by;
  int upper(){return by.rbegin()->first;}
};
G convert(G a){
    G b{};
    for(int j=0;j<7;j++)for(int i=0;i<64;i++){
        if(!(a[j]>>i&1))continue;
        int z=i+((i>>j)<<j);
        if(popcount(U(z))&1)z^=1<<j;
        b[j]|=1ull<<(z&63);
    }
    return b;
}
template<int I> W move1(W x){
    if constexpr(I==6)return x;
    else {
       constexpr W s=1<<I,t=~W(0)/((W(1)<<s)+1);
       return ((x&t)<<s)|((x>>s)&t);
    }
}
W trans(W w,int f){
   if(f&1)w=move1<0>(w);if(f&2)w=move1<1>(w);
   if(f&4)w=move1<2>(w);if(f&8)w=move1<3>(w);
   if(f&16)w=move1<4>(w);if(f&32)w=move1<5>(w);
   return w;
}
template<int...Order> bool enough(const G&g,const G&h,int need){
   W A=~0ull,B=~0ull;
   auto add=[&]<int i>(){
       W v=g[i]&h[i]&A&move1<i>(B);A^=v;B^=move1<i>(v);
   };
   (add.template operator()<Order>(),...);
   return 64-popcount(B)>=need;
}
W slow=0;
int bound(const G&a,const G&b,int k){
   if(enough<6,1,4,0,2,5,3>(a,b,k)||enough<3,5,2,0,4,1,6>(a,b,k)||enough<0,4,5,3,2,6,1>(a,b,k))return k;
   slow++;
   W neighbor[64]={},free=~0ull,seen;int mate[64];
   for(int j=0;j<7;j++)for(W s=a[j]&b[j];s;s&=s-1){
       int i=countr_zero(s);neighbor[i]|=1ull<<((i^(1<<j))&63);
   }
   auto path=[&](auto&self,int x)->bool{
       while(W s=neighbor[x]&~seen){
          W v=s&free;int y=63-countl_zero(v?v:s);
          seen|=1ull<<y;
          if(v||self(self,mate[y])){
             mate[y]=x;free&=~(1ull<<y);return true;
          }
       }
       return false;
   };
   for(int i=63;i>=0;i--){
      seen=0;path(path,i);if(64-popcount(free)>=k)break;
   }
   W test=0;for(W s=~free;s;s&=s-1){
      int i=countr_zero(s);int d=mate[i]^i;assert(!d||has_single_bit(U(d)));
      int j=d?countr_zero(U(d)):6;
      assert((a[j]&b[j])>>mate[i]&1);test|=1ull<<mate[i];
   }
   assert(popcount(test)==64-popcount(free));return popcount(test);
}
int main(){
    G g;vector<D>ds;
    long place=0,extra=0,compared=0,vars=0;
    while(cin>>g[0]){
        for(int i=1;i<7;i++)cin>>g[i];
        D d;d.a=convert(g);set<G> all;
        for(int a=0;a<7;a++)for(int b=0;b<a;b++)for(int x=0;x<128;x++)if(!((x>>a|x>>b)&1)){
            auto s=audit(g,a,b,x);all.insert(s.begin(),s.end());
        }
        vars+=all.size();
        for(auto&v:all)d.by[number(v)+cover(g,v)].emplace_back(convert(v),number(v));
        ds.push_back(std::move(d));
    }
    for(int b=0;b<int(ds.size());b++){
        auto &B=ds[b];array<int,7>p{0,1,2,3,4,5,6};
        do{
           int q[64];
           for(int i=0;i<64;i++){
               int x=i+64*(popcount(U(i))&1);q[i]=0;
               for(int d=0;d<6;d++)if(x>>p[d]&1)q[i]|=1<<d;
           }
           auto transform=[&](G g){
               G c{};for(int j=0;j<7;j++)for(W s=g[p[j]];s;s&=s-1)c[j]|=1ull<<q[countr_zero(s)];
               return c;
           };
           G f=transform(B.a);
           for(int t=0;t<128;t++){
               auto translate=[&](G g){
                  G u{};for(int d=0;d<7;d++)u[d]=trans(g[d],t^((popcount(U(t))&1)<<d));
                  return u;
               };
               G x=translate(f);
               for(int a=0;a<=b;a++){
                   place++;auto &A=ds[a];int goal=A.upper()+B.upper()+128-682;
                   int lower=bound(A.a,x,goal);if(lower>=goal)continue;
                   extra++;
                   for(auto&[k,ls]:B.by){
                       auto start=A.by.upper_bound(lower+682-128-k);if(start==A.by.end())continue;
                       for(auto&[z,n]:ls){
                           G y=translate(transform(z));
                           for(auto i=start;i!=A.by.end();++i)for(auto &[s,m]:i->second){
                              int h=n+m+128-682;assert(bound(s,y,h)>=h);compared++;
                           }
                       }
                   }
               }
           }
        }while(next_permutation(p.begin(),p.end()));
    }
    cout<<ds.size()<<" "<<vars<<" "<<place<<" "<<extra<<" "<<compared<<" "<<slow<<endl;
}

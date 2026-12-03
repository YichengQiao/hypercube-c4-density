struct Frame{
  array<int,7> p{0,1,2,3,4,5,6};int x[128];
  void reset(){x[0]=0;for(int i=1;i<128;i++)x[i]=x[i&(i-1)]^(1<<p[countr_zero(U(i))]);}
  G image(G g,int t=0){
    G w{};for(int d=0;d<7;d++)for(W b=g[d];b;b&=b-1){
       int a=x[site(countr_zero(b))]^t;
       if(par(t))a^=1<<p[d];
       w[p[d]]|=1ull<<(a/2);
    }
    return w;
  }
};
G normal(G raw){
    G g{};for(int d=0;d<7;d++)for(W v=raw[d];v;v&=v-1){
       int x=add(countr_zero(v),d,0);if(par(x))x^=1<<d;
       g[d]|=1ull<<(x/2);
    }
    return g;
}
G minusG(G a,G b){for(int d=0;d<7;d++)a[d]&=~b[d];return a;}
struct Match7{
  W adj[64]={},L=~0ull,R=~0ull,seen;int mate[64];int n=0;
  bool go(int x){
    if(W w=R&adj[x]){
       int y=countr_zero(w);R^=1ull<<y;mate[y]=x;return true;
    }
    while(W w=adj[x]&~seen){
       int y=countr_zero(w);seen|=1ull<<y;
       if(go(mate[y])){mate[y]=x;return true;}
    }
    return false;
  }
  Match7(G g,G h,int stop=65){
    for(int d=0;d<7;d++)for(W v=g[d]&h[d];v;v&=v-1){
       int i=countr_zero(v);adj[i]|=1ull<<(i^((1<<d)>>1));
    }
    for(int i=0;i<64;i++){seen=0;if(go(i)){L^=1ull<<i;if(++n>=stop)break;}}
    W used=0;for(W v=~R;v;v&=v-1){
       int i=countr_zero(v);assert(adj[mate[i]]>>i&1);used|=1ull<<mate[i];
    }
    assert(popcount(used)==n&&used==~L);
  }
  void save(G a,G b,string f){
    W l=L,r=~0ull,queue=l;
    while(queue){
       int x=countr_zero(queue);queue^=1ull<<x;
       for(W w=adj[x]&r;w;w&=w-1){
           int y=countr_zero(w);r^=1ull<<y;assert(!(R>>y&1));
           W s=1ull<<mate[y];if(!(s&l))l|=s,queue|=s;
       }
    }
    assert(popcount(l)+popcount(r)==128-n);
    set<pair<int,int>>edges;
    for(int k=0;k<2;k++)for(int d=0;d<7;d++)for(W w=(k?b:a)[d];w;w&=w-1){
        int x=(128*k+site(countr_zero(w)))&~(1<<d);
        edges.emplace(x,x+(1<<d));
    }
    for(int i=0;i<128;i++)if((par(i)?r:l)>>(i/2)&1)edges.emplace(i,i+128);
    assert(edges.size()==size(a)+size(b)+128-n);
    ofstream out(f);for(auto [x,y]:edges)out<<x<<" "<<y<<endl;
  }
};
struct Item{G g;int e,credit,diff;};
struct Domain{
   G g;int credit=0;vector<Item>x;
   Domain(Bank &s){
     g=normal(s.g);
     for(auto raw:s.v){
        auto a=normal(raw);int e=size(a);auto w=minusG(g,a);
        int r=Match7(w,w).n;assert(r<=4);
        int c=e+r;credit=max(c,credit);
        x.push_back({a,e,c,size(w)+size(minusG(a,g))});
     }
     sort(x.begin(),x.end(),[](auto &a, auto&b){return a.credit>b.credit;});
   }
};
vector<Domain>pool;
long all,slow,places,full,valid,augment;
int depth=-1;
bool easy(const G&a,const G&b,int n){
  return collect<1,5,6,0,3,2,4>(a,b)>=n||
         collect<4,3,2,1,0,6,5>(a,b)>=n||
         collect<0,1,2,3,4,5,6>(a,b)>=n;
}
void trial(const G& g,int i,int j,Frame &f,int t,const char*out){
  ++all;auto &a=pool[i],&b=pool[j];
  int aim=a.credit+b.credit-554;
  if(easy(g,b.g,aim))return;
  ++slow;Match7 base(g,b.g,aim);if(base.n>=aim)return;
  assert(g==f.image(a.g,t));
  ++places;full+=a.x.size()*b.x.size();
  for(auto&l:a.x){
     if(l.credit+b.credit-554<base.n)break;
     G s=f.image(l.g,t);
     for(auto&r:b.x){
        if(l.credit+r.credit-554<base.n)break;
        int value=min(l.diff,r.diff),goal=l.e+r.e-554+(value>depth);
        if(l.credit+r.credit-554==base.n&&value<=depth)continue;
        ++valid;
        if(easy(s,r.g,goal))continue;
        ++augment;Match7 check(s,r.g,goal);
        if(check.n<goal){
          int best=l.e+r.e+128-check.n;assert(best>=682);
          cout<<"record "<<best<<" "<<l.diff<<" "<<r.diff<<" "<<i<<" "<<j<<" "<<t;
          for(int z:f.p)cout<<" "<<z;cout<<endl;
          check.save(s,r.g,out);depth=value;
          if(best>=683)exit(0);
        }
     }
  }
}
int main(int ac,char**av){
   assert(ac==3);int n=atoi(av[1]);
   for(int s=0;s<n;s++){
      Bank a[16];int x,y,e;cin>>e;
      while(e--){
         cin>>x>>y;assert(cin&&x<y&&has_single_bit(U(x^y)));
         for(int i=0;i<8;i++)if((x^y)!=(1<<i)){
            int u=sl(x,i),r=countr_zero(U(u^sl(y,i)));
            a[2*i+(x>>i&1)].g[r]|=1ull<<sl(u,r);
         }
      }
      for(auto&b:a){
         b.get();pool.emplace_back(b);auto &p=pool.back();
         cout<<"input "<<size(p.g)<<" "<<p.credit<<" "<<p.x.size()<<endl;
      }
   }
   for(int i=0;i<16*n;i++){
      Frame f;
      do{
         f.reset();auto g=f.image(pool[i].g);
         for(int k=0;k<128;k++){
            if(k)for(int d=0;d<7;d++)g[d]=roll(roll(g[d],d),countr_zero(U(k)));
            for(int j=i;j<16*n;j++)trial(g,i,j,f,k^(k>>1),av[2]);
         }
      }while(next_permutation(f.p.begin(),f.p.end()));
      cout<<"counts "<<i<<" "<<all<<" "<<slow<<" "<<places<<" "<<full<<" "<<valid<<" "<<augment<<endl;
   }
}

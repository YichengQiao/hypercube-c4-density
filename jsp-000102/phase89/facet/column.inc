namespace columns {
using W=uint64_t;
W bit(int x){return W(1)<<x;}
using Q=array<W,64>;
int erase(int x,int i){return x%(1<<i)+(x>>(i+1)<<i);}
int site(int x,int p,int b=0){return x+(x>>p<<p)+(b<<p);}
int phys(int x){return (x&15)+(popcount(U(x))%2)*16;}
Q toGraph(const array<U,6>&w){
 Q a{};
 for(int x=0;x<64;x++)for(int i=0;i<6;i++)if(w[i]>>erase(x,i)&1)a[x]|=bit(x^(1<<i));
 return a;
}
Q load(){
 array<U,6>w;for(auto&v:w)cin>>v;return toGraph(w);
}
Q capgraph(Q a,Q const&b){for(int i=0;i<64;i++)a[i]&=b[i];return a;}
void add(Q&a,int x,int y){a[x]|=bit(y);a[y]|=bit(x);}
void expand(Graph g,Q&a,int p,int b){
 for(int i=0;i<16;i++)for(U w=g[i];w;w&=w-1)add(a,site(phys(i),p,b),site(phys(countr_zero(w)+16),p,b));
}
W parity=0;
struct Cap {int n; W force;};
Cap eval(Q const&a,W banned,int minimum,bool need){
 const W l=~banned&parity,r=~banned&~parity;
 W un=l|r,seen;
 int mate[64],n=popcount(un);
 auto dfs=[&](auto&&rec,int x)->bool{
    if(W q=un&a[x]){
       int j=countr_zero(q);mate[x]=j;mate[j]=x;un^=bit(j);return true;
    }
    while(W q=r&a[x]&~seen){
       int j=countr_zero(q);seen|=bit(j);
       if(rec(rec,mate[j])){mate[x]=j;mate[j]=x;return true;}
    }
    return false;
 };
 for(W v=l;v;v&=v-1){
    seen=0;int x=countr_zero(v);
    if(dfs(dfs,x)){un^=bit(x);if(--n<minimum)return {n,0};}
 }
 W must=un;
 if(need){
    W front=must;
    while(front){
      W adj=0,more=0;
      for(W q=front;q;q&=q-1)adj|=a[countr_zero(q)];
      for(W q=adj&~banned&~un;q;q&=q-1)more|=bit(mate[countr_zero(q)]);
      front=more&~must;must|=front;
    }
 }
 return {n,must};
}
struct High{
 int index,fee;
 Q graph,out;
 W far;
};
using Mask=array<W,4>;
struct Trial{
 Q a[4];
 vector<array<int,3>> risk;
 int visits=0,target,lo,hi;
 Trial(Q const&lower,Q const&far,High const&h,int p,int k,int l):target(k),lo(l),hi(h.fee){
   a[0]=capgraph(h.graph,lower);
   a[1]=capgraph(far,lower);
   a[2]=h.out;
   a[3]={};
   for(int j=0;j<32;j++){
       int x=site(j,p),y=site(j,p,1);
       W w=lower[x];
       for(;w;w&=w-1){
          int z=countr_zero(w);
          if(z!=y&&(lower[y]&bit(z^(1<<p))))a[3][j]|=bit(erase(z,p));
       }
       if(h.graph[x]&bit(y))risk.push_back({x,y,192+j});
       if(far[x]&bit(y))risk.push_back({64+x,64+y,192+j});
   }
   for(W q=h.far;q;q&=q-1){
      int i=countr_zero(q);risk.push_back({i,64+i,128+i});
   }
 }
 bool go(Mask ban){
    if(++visits>3000)return true;
    auto c0=eval(a[0],ban[0],38,true);if(c0.n<38)return false;
    auto c1=eval(a[1],ban[1],21+hi,true);if(c1.n<21+hi)return false;
    int t=85-min(c1.n,64-lo);
    auto c2=eval(a[2],ban[2],t,true);if(c2.n<t)return false;
    auto c3=eval(a[3],ban[3],target,true);if(c3.n<target)return false;
    Mask raw{c0.force,c1.force,c2.force,c3.force};
    Mask must{c0.n==38?raw[0]:0,c1.n+c2.n==85?raw[1]:0,c2.n==t?raw[2]:0,c3.n==target?raw[3]:0};
    auto has=[](Mask const&m,int x){return (m[x/64]>>(x%64))&1;};
    int best=-1;array<int,3> choice{};
    Mask next=ban;
    for(auto v:risk){
       if(has(ban,v[0])||has(ban,v[1])||has(ban,v[2]))continue;
       int q=0;
       for(int i:v)q+=4*has(must,i)+has(raw,i);
       if(q>=12)return false;
       if(q>=8){
          for(int i:v)if(!has(must,i))next[i/64]|=bit(i%64);
       }else if(q>best){choice=v;best=q;}
    }
    if(next!=ban)return go(next);
    if(best<0)return true;
    for(int i:choice)if(!has(must,i)){
       Mask x=ban;x[i/64]|=bit(i%64);if(go(x))return true;
    }
    return false;
 }
};
struct Sweep:Eval{
 int p;
 Q lowfar;
 vector<High> high;
 long kept=0,cross=0,pass=0,nodes=0,unknown=0;
 Sweep(int ID):Eval(ID){
    int n;cin>>p>>n;
    lowfar=load();
    while(n--){
       High h;cin>>h.index>>h.fee>>h.far;
       h.graph=load(); h.out=capgraph(h.graph,load());
       assert(eval(h.out,0,0,false).n==64-h.fee);high.push_back(h);
    }
    assert(cin);
 }
 bool test(){
    for(auto u:rows){
       if(u.c+u.d>hi)continue;
       auto A=build(0,u.a,hi-u.d);if(tests>stop)return false;if(A.empty())continue;
       auto B=build(1,u.b,hi-A.front().score);if(tests>stop)return false;if(B.empty())continue;
       for(auto &a:A){
          if(a.score+B.front().score>hi)break;
          for(auto &b:B){
             int cost=a.score+b.score;
             if(cost>hi)break;
             if(++tests>stop)return false;
             U ban=cost==hi?link&force(a)&force(b):0;
             if(greedy(a.g,b.g,ban)<target)continue;
             auto r=rel(a.g,b.g).match(ban);
             if(r.cap<target)continue;
             U must=r.cap==target?r.force:0;
             if(must&&cost==hi&&(
              rel(a.g,far[0]).match(link&must&b.force).cap<32-a.score||
              rel(b.g,far[1]).match(link&must&a.force).cap<32-b.score))continue;
             Q x{};expand(a.g,x,p,0);expand(b.g,x,p,1);
             for(;must;must&=must-1){
                int v=site(phys(countr_zero(must)),p);add(x,v,v^(1<<p));
             }
             int c=max(lo,64-eval(capgraph(x,lowfar),0,64-hi,false).n);
             if(c>hi)continue;
             kept++;
             for(auto &h:high){
                if(c+h.fee>43)continue;
                if(++cross>2000000)return false;
                if(eval(capgraph(x,h.graph),0,38,false).n<38)continue;
                pass++;
                Trial s(x,lowfar,h,p,target,c);
                if(s.go({0,0,0,~W(UINT_MAX)})){
                   cerr<<ID<<" "<<h.index<<" "<<s.visits<<" "<<p;
                   for(auto&g:{a.g,b.g})for(auto y:g)cerr<<" "<<y;
                   cerr<<endl; unknown++;
                   if(unknown>=100)return false;
                }
                nodes+=s.visits;
             }
          }
       }
    }
    return true;
 }
};
}
int main(){
 prepB();for(int i=0;i<64;i++)if(popcount(U(i))%2==0)columns::parity|=columns::bit(i);
 stop=3000000;
 int id;while(cin>>id){
    columns::Sweep s(id);
    bool done=s.test();
    cout<<id<<" "<<done<<" "<<s.tests<<" "<<s.kept<<" "<<s.cross<<" "<<s.pass<<" "<<s.nodes<<" "<<s.unknown<<endl;
 }
}

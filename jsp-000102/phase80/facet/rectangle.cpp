#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
using G=array<uint16_t,5>;
using V=array<int,5>;
int slot(int x,int i){int m=(1<<i)-1;return (x&m)|((x>>1)&~m);}
int put(int x,int i){int m=(1<<i)-1;return (x&m)|((x&~m)<<1);}
V spec(const G&a){V v;for(int d=0;d<5;d++)v[d]=popcount(a[d]);return v;}
struct Move{
 V p;int k;
 int v[32],to[5][16];
 Move(V q,int t):p(q),k(t){v[0]=k;
  for(int x=1;x<32;x++)v[x]=v[x&(x-1)]^(1<<p[countr_zero(U(x))]);
  for(int d=0;d<5;d++)for(int x=0;x<16;x++)to[d][x]=slot(v[put(x,d)],p[d]);}
 G apply(G a)const{
   G b{};for(int d=0;d<5;d++)for(U w=a[d];w;w&=w-1)b[p[d]]|=1<<to[d][countr_zero(w)];return b;}
};
using Graph=array<uint16_t,16>;
Graph graph(G a){
 Graph v{};
 for(int t=0;t<16;t++)for(int d=0;d<5;d++){
   int x=t+(popcount(U(t))%2)*16;
   if(a[d]>>slot(x,d)&1)v[t]|=1<<(t^(1<<d&15));
 }
 return v;
}
int bound(Graph a,Graph b){
 U left=65535,right=65535,avail;int mate[16];
 for(int i=0;i<16;i++){a[i]&=b[i];if(U q=a[i]&right){
   int j=countr_zero(q);mate[j]=i;right^=1<<j;left^=1<<i;}}
 auto add=[&](auto &self,int i)->bool{
   while(U q=a[i]&avail){
    int j=countr_zero(q);avail^=1<<j;
    if((right>>j&1)||self(self,mate[j])){right&=~(1<<j);mate[j]=i;return true;}
   }
   return false;
 };
 for(U p=left;p;p&=p-1){avail=65535;add(add,countr_zero(p));}
 return 16+popcount(right);
}
vector<Move>ops;
vector<G>obs;
vector<int>root,op,inv,where,nh;
vector<Graph>gr;
vector<V>cols;
map<G,int>idx;
void push(G g){
 if(idx.count(g))return;
 int id=where.size();where.push_back(obs.size());
 for(int i=0;i<int(ops.size());i++){
   G x=ops[i].apply(g);if(idx.count(x))continue;
   idx[x]=obs.size();obs.push_back(x);root.push_back(id);op.push_back(i);
   gr.push_back(graph(x));cols.push_back(spec(x));nh.push_back(16-popcount(x[4]));
 }
}
void two(int t){
 // holes 0 and t at distance 3 or 4. 8 doubled and 24 free slots.
 vector<U>sq,slots;U h=(1u<<t)|1,in=0;
 auto bit=[](int x,int d){return 1u<<(d*8+slot(x,d));};
 for(int d=0;d<4;d++){in|=bit(0,d)|bit(t,d);
 for(int j=0;j<d;j++)for(int x=0;x<16;x++)if(!(x&(1<<j|1<<d)))
 sq.push_back(bit(x,d)|bit(x^(1<<j),d)|bit(x,j)|bit(x^(1<<d),j));}
 for(U s=~in;s;s&=s-1)slots.push_back(s&-s);
 auto go=[&](auto&self,int d,U a,U b)->void{
   if(d==24){
     G g;for(int k=0;k<4;k++)g[k]=((a>>(8*k))&255)|(((b>>(8*k))&255)<<8);
     g[4]=~h;push(g);return;
   }
   auto extend=[&](U s){for(U f:sq)if((s&f)==f)return false;return true;};
   U c=slots[d];if(extend(a|c))self(self,d+1,a|c,b);if(extend(b|c))self(self,d+1,a,b|c);
 };
 go(go,0,in,in);
}
void setup(){
 V p{0,1,2,3,4};
 do{for(int k=0;k<32;k++)ops.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()-1));
 G q;
 while(cin>>q[0]){
   for(int i=1;i<5;i++)cin>>q[i];
   int n=0;for(auto w:q)n+=popcount(w);assert(n==55||n==56);
   for(int d=0;d<5;d++)if(popcount(q[d])==68-n){
       swap(p[4],p[d]);push(Move(p,0).apply(q));swap(p[4],p[d]);
   }
 }
 two(7);two(15);
 for(int h:{2,3,4})cerr<<h<<" "<<count_if(where.begin(),where.end(),[&](int id){return nh[id]==h;})<<" "<<count(nh.begin(),nh.end(),h)<<endl;
}

vector<vector<uint8_t>>lim;
int tab[155][768],mult[768][768],col[100000],typeid4[24][24][24][24];
U possible[24][24][24];
using L=array<int,4>;
vector<L> types={{39,43,44,44},{40,42,44,44},{40,43,43,44},{41,41,44,44},{41,42,43,44},{42,42,42,44},{42,42,43,43},{38,44,44,44}};
vector<int> adj[155][5][5];
int mv(int j,int i){return tab[root[i]][mult[j][op[i]]];}
int rank_(int i,int j){return lim[root[i]][mv(inv[op[i]],j)];}
void build(){
 assert(where.size()==155&&obs.size()==93696);
 map<V,int> p,q;
 for(int i=0;i<768;i+=32)p[ops[i].p]=i;
 for(int i=0;i<768;i++)for(int j=0;j<768;j++){
  V v;for(int d=0;d<5;d++)v[d]=ops[i].p[ops[j].p[d]];
  mult[i][j]=p.at(v)+ops[i].v[ops[j].k];
 }
 for(auto &m:mult)inv.push_back(find(begin(m),end(m),0)-begin(m));
 for(U i=0;i<obs.size();i++){
    if(!q.contains(cols[i])){int n=q.size();q[cols[i]]=n;}
    col[i]=q.at(cols[i]);
 }
 assert(q.size()==21);
 for(auto [a,i]:q)for(auto [b,j]:q)for(auto [c,k]:q)for(auto [d,l]:q){
    L v;for(int s=0;s<4;s++)v[s]=a[s]+b[s]+c[s]+d[s];
    sort(v.begin(),v.end());auto it=find(types.begin(),types.end(),v);
    if(it==types.end()||a[4]+b[4]+c[4]+d[4]!=51)continue;
    typeid4[i][j][k][l]=1+(it-types.begin());possible[i][j][k]|=1u<<l;
 }
 for(int i:where){
    for(int k=0;k<768;k++)tab[root[i]][k]=idx.at(ops[k].apply(obs[i]));
    vector<uint8_t>v;
    for(int j=0;j<int(obs.size());j++){
       int n=nh[i]+nh[j]<5?0:bound(gr[i],gr[j]);v.push_back(n);
       assert(n<=21);for(int k=17;k<=n;k++)adj[root[i]][nh[j]][k-17].push_back(j);
    }
    lim.push_back(v);
 }
}
long matchok[8],mags[8][9],visits=0;

using W=uint64_t;
int xx(int i){return i+(popcount(U(i&15))%2? (i<16?16:-16):0);}
struct Mask{int cap;U force;};
struct Link{
 U adj[32]{};
 Link(int i,int j){
  for(int k=0;k<16;k++){
   U u=gr[i][k]&gr[j][k];adj[k]=u<<16;
   while(u){int b=countr_zero(u);u&=u-1;adj[16+b]|=1u<<k;}}}
 // Bipartite numbering left 0..15, right 16..31.
 Mask match(U ban){
  U avail,free=~ban;int mate[32];
  for(U w=free&65535;w;w&=w-1){
   int i=countr_zero(w);
   if(U q=adj[i]&free){int j=countr_zero(q);mate[i]=j;mate[j]=i;free^=1u<<i|1u<<j;}
  }
  auto add=[&](auto&self,int i)->bool{
     while(U q=adj[i]&avail){
       int j=countr_zero(q);avail^=1u<<j;
       if((free>>j&1)||self(self,mate[j])){
           mate[i]=j;mate[j]=i;free&=~(1u<<j);return true;}}
     return false;};
  for(U w=free&65535;w;w&=w-1){
    int i=countr_zero(w);avail=~ban;
    if(add(add,i))free^=1u<<i;
  }
  int cap=(32-popcount(ban)+popcount(free))/2;
  U todo=free,pos=free,visited=ban;
  while(todo){
    int i=countr_zero(todo);todo&=todo-1;U q=adj[i]&~visited;
    visited|=q;
    while(q){int j=countr_zero(q);q&=q-1;assert(!(free>>j&1));
      U k=(1u<<mate[j])&~pos;todo|=k;pos|=k;}
  }
  assert(!(pos&visited));return {cap,pos};
 }
};
using Array=array<U,4>;
long viable[8],post[8],use[8][8];
int mode;
ofstream files[8];
int target_k=38;
void physical(L c,Array m,int k){
 U g[2][6]{};W h=0;
 for(int a=0;a<4;a++){
   const auto&gg=obs[c[a]];h|=W(gg[4])<<(16*a);
   for(int d=0;d<4;d++)for(int b=0;b<2;b++)
    g[b][d]|=((gg[d]>>(8*b))&255u)<<(8*a);
   for(U w=m[a];w;w&=w-1){
     int y=xx(countr_zero(w));g[y>>4][4+a/2]|=1u<<((y&15)+16*(a%2));}
 }
 V v{0,1,2,3,4};
 auto count=[&](int d){return popcount(g[0][d])+popcount(g[1][d]);};
 stable_sort(v.begin(),v.begin()+4,[&](int i,int j){return count(i)<count(j);});
 for(int d=0;d<4;d++)assert(count(v[d])==types[k][d]);
 assert(count(4)<=38&&count(5)<=target_k&&popcount(h)==51);
 int y[64]={};
 for(int x=0;x<64;x++){y[x]=x&48;for(int d=0;d<4;d++)y[x]|=(x>>v[d]&1)<<d;}
 W missing=0;
 for(W w=~h;w;w&=w-1)missing|=1ull<<y[countr_zero(w)];
 U out[12]{};
 for(int b=0;b<2;b++)for(int d=0;d<6;d++){
    int i=d<4?v[d]:d;
    for(U w=g[b][i];w;w&=w-1)out[6*b+d]|=1u<<slot(y[put(countr_zero(w),i)],d);
 }
 files[k].write((char*)&missing,8);files[k].write((char*)out,48);
}
void emit(L ids,Array forced,int f){
   post[f]++;
   int t=0;for(int x:forced)t+=popcount(U(x));
   use[f][t/10]++;
   physical(ids,forced,f);
}
template<class F>bool propagate(array<Link,4>&links,L need,array<Mask,4>known,Array ban,F save){
   Array must{};
   bool changed=true;
   while(changed){
     changed=false;
     for(int i=0;i<4;i++){
       U blocked=must[i^1]&must[i^2]&must[i^3]&~ban[i];
       if(blocked&must[i])return false;
       if(blocked){
          ban[i]|=blocked;known[i]=links[i].match(ban[i]);
          if(known[i].cap<need[i])return false;
       }
       if(known[i].cap==need[i]&&must[i]!=known[i].force){
          assert(!(must[i]&~known[i].force));must[i]=known[i].force;changed=true;
       }
     }
   }
   U z=known[0].force&known[1].force&known[2].force&known[3].force;
   if(z){
      z&=-z;bool ok=false;
      for(int i=0;i<4;i++)if(known[i].cap>need[i]){
         auto n=ban;n[i]|=z;auto m=known;m[i]=links[i].match(n[i]);
         assert(m[i].cap==known[i].cap-1);
         ok|=propagate(links,need,m,n,save);
      }
      return ok;
   }
   save(must);return true;
}
void leaf(int a,int b,int c,int d,int f,int u,int v,int w,int x){
 matchok[f]++;mags[f][u+v+w+x-76]++;
 if(mode>=0&&mode!=f)return;
 array<Link,4> links={Link(a,b),Link(c,d),Link(a,c),Link(b,d)};
 array<Mask,4>ms;
 L cap={u,x,v,w};
 for(int i=0;i<4;i++){ms[i]=links[i].match(0);assert(ms[i].cap==cap[i]);}
 bool ok=false;
 for(int j=38-x;j<=u;j++)for(int k=target_k-w;k<=v;k++)
     ok|=propagate(links,{j,38-j,k,target_k-k},ms,Array{},[&](Array m){emit({a,b,c,d},m,f);});
 viable[f]+=ok;
}
void solve(int a){
 vector<int>cand;
 for(int k=2;k<=4;k++)for(int b:adj[root[a]][k][2])cand.push_back(b);
 for(int i=0;i<int(cand.size());i++)for(int j=i;j<int(cand.size());j++){
    int b=cand[i],c=cand[j];
    U ok=possible[col[a]][col[b]][col[c]];
    if(!ok)continue;
    int t=13-nh[a]-nh[b]-nh[c];assert(t>=2&&t<=4);
    // Opposite to AB is CD, opposite to AC is BD.
    int u=lim[root[a]][b],v=lim[root[a]][c];
    if(adj[root[b]][t][21-v].size()>adj[root[c]][t][21-u].size()){swap(b,c);swap(u,v);}
    auto&ys=adj[root[b]][t][21-v];visits+=ys.size();
    for(int y:ys){
       int w=lim[root[b]][y];
       if(w>v||(w==v&&root[b]<root[a]))continue;
       int d=mv(op[b],y);
       if(!(ok>>col[d]&1))continue;
       int x=rank_(c,d);
       if(u+x<38||x>u||(x==u&&root[c]<root[a])||(x==u&&w==v&&root[d]<root[a]))continue;
       int f=typeid4[col[a]][col[b]][col[c]][col[d]]-1;
       assert(u>=19&&v>=19&&v+w>=38&&f>=0);
       leaf(a,b,c,d,f,u,v,w,x);
    }
 }
}
int main(int ac,char**av){
 ios::sync_with_stdio(false);cin.tie(nullptr);assert(ac==2);mode=-1;
 for(int k=0;k<8;k++){files[k].open(string(av[1])+"/near"+to_string(k),ios::binary);assert(files[k]);}
 setup();build();
 for(U i=0;i<where.size();i++)solve(where[i]);
 cerr<<"visits "<<visits<<endl;
 for(int i=0;i<8;i++){cerr<<i<<" "<<matchok[i];for(long x:mags[i])cerr<<" "<<x;cerr<<" : "<<viable[i]<<" "<<post[i];for(long x:use[i])cerr<<" "<<x;cerr<<endl;}
return 0;
}

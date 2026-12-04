namespace anchors {
using namespace columns;
using Cube=array<U,6>;
const Cube goal{20,20,20,21,20,26};
Cube domain[10];
int sector(int p){return p<3?p:4;}
int restrict(int v,int i){return v%(1<<i)+((v>>(i+1))<<i);}
void setup(){
 for(int p=0;p<5;p++)for(int x=0;x<64;x++)for(int t=0;t<6;t++)if(t!=p)
    domain[2*p+(x>>p&1)][t]|=1u<<restrict(x,t);
}
Cube pack(Graph g,int p,int b){
 Cube e{};
 for(int i=0;i<16;i++)for(U a=g[i];a;a&=a-1){
    int x=site(phys(i),p,b), y=site(phys(countr_zero(a)+16),p,b);
    int t=countr_zero(U(x^y));e[t]|=1u<<restrict(x,t);
 }
 return e;
}
struct Body{Cube g;int lo;};
bool merge(Cube &a,Cube &e,Body const&b,int key){
 for(int i=0;i<6;i++){
   auto d=domain[key][i];
   if((a[i]^b.g[i])&e[i]&d)return false;
   a[i]|=b.g[i];e[i]|=d;
   if(popcount(a[i])>goal[i]||popcount(a[i]|~e[i])<goal[i])return false;
 }
 return true;
}
struct Shelf{
 vector<Body>b;
 vector<pair<U,int>> idx;
 int key;
 U sign(int p,Cube const&x)const{
   U r=0;
   for(int i=0;i<6;i++)if(i!=p/2&&i!=key/2)
    r=(r<<8)|_pext_u32(x[i],domain[p][i]&domain[key][i]);
   return r;
 }
 void order(int p){
   idx.clear();
   int i=0;for(auto&a:b)idx.push_back({sign(p,a.g),i++});
   sort(idx.begin(),idx.end());
 }
};
struct Board{
 int id,lo,hi;
 Q lowfar;
 vector<High> high;
 int order[4]={0,1,2,4};
 Shelf shelves[10];
 long total=0,test=0,leaf=0,feasible=0,attempts=0,visits=0;
 bool spilled=false;
 Board(int i):id(i){
    int n;cin>>lo>>hi>>n;lowfar=load();
    while(n--){
       High h;cin>>h.index>>h.fee>>h.far;
       h.graph=load(); h.out=capgraph(h.graph,load());
       assert(eval(h.out,0,0,false).n==64-h.fee);high.push_back(h);
    }
    for(int p:order){
       Eval r(id);int dim;cin>>dim;assert(dim==p);
       for(int b=0;b<2;b++){
         Shelf &a=shelves[p*2+b];a.key=p*2+b;
         for(auto rec:r.rows)if(rec.a==b){
           auto X=r.build(b,rec.b,hi-rec.d);if(r.tests>stop){spilled=true;continue;}
           for(auto f:X)a.b.push_back({pack(f.g,p,b),f.score+rec.d});
           total+=X.size();
         }
       }
    }
    assert(cin);
    auto size=[&](int p){return shelves[p*2].b.size()+shelves[p*2+1].b.size();};
    sort(begin(order),end(order),[&](int p,int q){return pair(size(p),p)<pair(size(q),q);});
 }
 bool last(Cube a,Cube known,int loss){
    leaf++;
    for(int i=0;i<6;i++)if(popcount(a[i]|~known[i])==goal[i])a[i]|=~known[i];
    Q x=toGraph(a);
    for(int i=0;i<64;i++)for(W m=x[i];m;m&=m-1)for(W q=m&(m-1);q;q&=q-1){
       int j=countr_zero(m),z=countr_zero(q);
       if((x[j]&x[z])&~bit(i))return true;
    }
    loss=max(loss,64-eval(capgraph(x,lowfar),0,64-hi,false).n);
    if(loss>hi)return true;
    feasible++;
    for(auto &h:high){
       if(loss+h.fee>43)continue;
       attempts++;if(attempts>1000000)return false;
       if(eval(capgraph(x,h.graph),0,38,false).n<38)continue;
       Trial u(x,lowfar,h,0,0,loss);
       bool ok=u.go({0,0,0,~W(0)});visits+=u.visits;
       if(ok)return false;
    }
    return true;
 }
 bool search(int d,int anchor,Cube const&a,Cube const&e,int loss){
    if(d==4)return last(a,e,loss);
    int p=order[d];
    for(int b=0;b<2;b++){
       Shelf &t=shelves[2*p+b];U w=t.sign(anchor,a);
       auto i=lower_bound(t.idx.begin(),t.idx.end(),pair(w,0));
       while(i!=t.idx.end()&&i->first==w){
          if(++test>20000000)return false;
          auto &f=t.b[(i++)->second];Cube A=a,E=e;
          if(merge(A,E,f,t.key)&&!search(d+1,anchor,A,E,max(loss,f.lo)))return false;
       }
    }
    return true;
 }
 bool run(){
   if(spilled)return false;
   for(int b=0;b<2;b++){
      Shelf &anchor=shelves[2*order[0]+b];
      if(anchor.b.empty())continue;
      for(int j=1;j<4;j++)for(int r=0;r<2;r++)shelves[2*order[j]+r].order(anchor.key);
      for(auto &u:anchor.b)if(!search(1,anchor.key,u.g,domain[anchor.key],max(lo,u.lo)))return false;
   }
   return true;
 }
};
}
int main(){
 prepB();for(int i=0;i<64;i++)if(popcount(U(i))%2==0)columns::parity|=columns::bit(i);
 anchors::setup();
 int id;while(cin>>id){
   anchors::Board s(id);
   bool done=s.run();
   cout<<id<<" "<<done<<" "<<s.spilled<<" "<<s.total<<" "<<s.test<<" "<<s.leaf<<" "<<s.feasible<<" "<<s.attempts<<" "<<s.visits<<endl;
 }
}

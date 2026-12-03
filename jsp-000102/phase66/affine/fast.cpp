#define main independent_phase64_main
#include "../../phase64/censuscheck/conditional.cpp"
#undef main
#include <cassert>
#include <cstdio>
#include <numeric>
#include <tuple>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using namespace std;
constexpr L full=(L(1)<<40)-1;
struct Entry{int c=0;L y=full,n=full;vector<L> words;};
unordered_map<L,Entry> tables;

Entry& query(U w,int h,int c){
 L key=(L(w)<<8)|h;
 auto [it,fresh]=tables.try_emplace(key);
 Entry &e=it->second;if(!fresh)return e;e.c=c;
 Half &a=get(split(w,0)),&b=get(split(w,1));int present=255^h;
 int clash=induced[present]|((int(w>>24)&present)<<12);
 for(int i=a.max;i>=0 && i+b.max>=c;i--)for(int x:a.layers[i]){
  int j=c-i,allowed=all^(x&clash);assert(b.cap[allowed]<=j);
  if(b.cap[allowed]!=j)continue;
  for(auto v:b.layers[j])if(!(v&~allowed)){
   L z=combine(x,v);e.y&=z;e.n&=~z;e.words.push_back(z);
  }
 }
 assert(!e.words.empty());

 return e;
}
struct Square{L holes=0;int n=0;array<int,4> ids{};};
struct ByteCoordinates {
 int block;L mask=0;array<unsigned char,256> read{},write{};
 void initialize(const int*slots){
     block=slots[0]/64;
     for(int j=0;j<8;j++){assert(slots[j]/64==block);mask|=L(1)<<(slots[j]%64);}
     assert(popcount(mask)==8);
     for(int local=0;local<256;local++){
         int phys=0;for(int j=0;j<8;j++)if(local>>j&1){
             int bit=slots[j]%64,rank=popcount(mask&((L(1)<<bit)-1));
             phys|=1<<rank;
         }
         read[phys]=local;write[local]=phys;
     }
 }
 unsigned get(L bits)const{
 #ifdef __BMI2__
   return read[_pext_u64(bits,mask)];
 #else
   unsigned t=0,j=0;for(L k=mask;k;k&=k-1,j++)if(bits&(k&-k))t|=1u<<j;return read[t];
 #endif
 }
 L put(unsigned bits)const{
 #ifdef __BMI2__
   return _pdep_u64(write[bits],mask);
 #else
   L result=0;unsigned t=write[bits],j=0;for(L k=mask;k;k&=k-1,j++)if(t>>j&1)result|=k&-k;return result;
 #endif
 }
};
struct Map{
 U w;int holes[8],slot[40],cap[256];array<ByteCoordinates,5> bits;ByteCoordinates hp;

};
struct Row{int need;array<Map,8> cells;};
array<Row,20> rows;
vector<Square> sq;
struct Board{array<L,8> yes{},no{};};
struct Local{Map*m;Entry*t;};
struct Test{int slack;array<Local,8> cells;};
array<Test,20> use;
vector<int> order;
vector<Square> body;
L gather(const array<L,8>&data,const Map&m){
 L result=0;for(int k=0;k<5;k++)result|=L(m.bits[k].get(data[m.bits[k].block]))<<(8*k);
 return result;
}
void push(array<L,8>&data,L w,const Map&m){
 for(int k=0;k<5;k++)if((w>>(8*k))&255)data[m.bits[k].block]|=m.bits[k].put((w>>(8*k))&255);
}
int cross_target=85;
int joint_phase=0;
array<array<int,7>,128> common;
bool matching(Board&s){
    int room=128-cross_target-popcount(s.no[6])-popcount(s.no[7]);if(room<0)return false;
    array<int,128> mt;mt.fill(-1);array<int,128> mark{};int tick=0,size=0;
    auto available=[&](int v){return !(s.no[6+(v>>6)]>>(v&63)&1);};
    auto augment=[&](auto&& rec,int v)->bool{
        if(mark[v]==tick)return false;mark[v]=tick;
        for(int ax=6;ax>=0;ax--){int t=common[v][ax];
            if(t==-2||(t>=0&&!(s.yes[t/64]>>(t%64)&1)))continue;
            int w=v^(1<<ax);if(!available(w))continue;
            if(mt[w]<0||rec(rec,mt[w])){mt[w]=v;return true;}
        }return false;
    };
    for(int v=0;v<128;v++)if(!(popcount((unsigned)v)&1)&&available(v)){
        ++tick;if(augment(augment,v)&&++size>room)return false;
    }
    if(room==size){
        array<bool,128> covered{};for(int w=0;w<128;w++)if(mt[w]>=0){covered[w]=true;covered[mt[w]]=true;}
        for(int v=0;v<128;v++)if(available(v)&&!covered[v])s.yes[6+(v>>6)]|=L(1)<<(v&63);
    }
    return true;
}
bool propagate(Board &s,const array<unsigned char,20>&force){
 while(true){
  auto old=s;
  for(int a=0;a<8;a++)if(s.yes[a]&s.no[a])return false;
  for(int k=0;k<7;k++){
   int lo=0,hi=0,end=k==6?8:k+1,goal=k<3?43:k<6?39:cross_target;
   for(int a=k;a<end;a++){lo+=popcount(s.yes[a]);hi+=64-popcount(s.no[a]);}
   if(lo>goal||hi<goal)return false;
   for(int a=k;a<end;a++){if(lo==goal)s.no[a]=~s.yes[a];if(hi==goal)s.yes[a]=~s.no[a];}
  }
  for(int l:order){
   auto&b=use[l];array<L,8> saw{},any{};array<bool,8> ok{};int charged=0;
   for(int j=0;j<8;j++){
    auto&m=*b.cells[j].m;auto&t=*b.cells[j].t;
    auto y=gather(s.yes,m),n=gather(s.no,m);
    if(!(y&t.n)&&!(n&t.y)){
     if((y&~t.y)==0&&(n&~t.n)==0){ok[j]=true;saw[j]=t.y;any[j]=full^t.n;}
     else{ L allw=full,var=0;for(L w:t.words)if((w&y)==y && !(w&n)){allw&=w;var|=w;}
       ok[j]=(allw!=full);saw[j]=allw;any[j]=var;}
    }
    if(!ok[j]){
     if(force[l]>>j&1)return false;
     charged+=max(1,t.c-40+popcount(n));
     if(charged>b.slack)return false;
    }
   }
   for(int j=0;j<8;j++)if(ok[j]&&(charged==b.slack||(force[l]>>j&1))){
    auto&m=*b.cells[j].m;push(s.yes,saw[j],m);push(s.no,full^any[j],m);
   }
  }
  for(const auto&q:body){
   int missing=-1;bool multiple=false;
   for(int j=0;j<q.n;j++){int x=q.ids[j];if(!(s.yes[x/64]>>(x%64)&1)){
     if(missing>=0){multiple=true;break;}missing=x;}}
   if(multiple)continue;if(missing<0)return false;s.no[missing/64]|=L(1)<<(missing%64);
  }
  if(joint_phase>=3&&!matching(s))return false;
  if(old.yes==s.yes&&old.no==s.no)return true;
 }
}
int depth_limit=2,slack_limit=2,node_limit=100;
int nodes=0,peak=0,mixed=0;
bool refute(Board s,array<unsigned char,20> force,unsigned branched,int depth){
 if(++nodes>node_limit)return false;
 if(!propagate(s,force))return true;
 if(depth==depth_limit)return false;
 int layer=-1;unsigned eligible=0;int owed=0;int best=1000;
 Map* hot=nullptr;vector<L> options;
 for(int l:order){
  const auto&test=use[l];if(!mixed&&layer>=0)break;
  unsigned mask=0;int charge=0;array<L,8> y{},n{};
  for(int j=0;j<8;j++){
   auto&c=test.cells[j];y[j]=gather(s.yes,*c.m);n[j]=gather(s.no,*c.m);
   bool can=!(y[j]&c.t->n)&&!(n[j]&c.t->y);
   if(can&&((y[j]&~c.t->y)||(n[j]&~c.t->n))){
    can=false;for(L z:c.t->words)if((z&y[j])==y[j]&&!(z&n[j])){can=true;break;}}
   if(can)mask|=1u<<j;else charge+=max(1,c.t->c-40+popcount(n[j]));
  }
  if(charge>test.slack)return true;
  unsigned allow=mask&~force[l]&255;int unpaid=test.slack-charge;
  if(mixed&&(unpaid==0||force[l])){
   unsigned known=(unpaid==0?mask:force[l]);
   for(int j=0;j<8;j++)if((known>>j&1)&& (y[j]|n[j])!=full){
    auto &c=test.cells[j];vector<L> os;
    for(L z:c.t->words)if((z&y[j])==y[j]&&!(z&n[j])){
      os.push_back(z);if((int)os.size()>=min(best,25))break;}
    if(os.empty())return true;
    if((int)os.size()>1&&(int)os.size()<min(best,25)){best=os.size();hot=c.m;options=std::move(os);}
   }
  }
  if(!(branched>>l&1)&&unpaid>0&&unpaid<=(mixed>=2?4:2) && popcount(allow)>unpaid){
   int n=popcount(allow),cost=1;for(int j=1;j<=unpaid;j++)cost=cost*(n-j+1)/j;
   if(cost<best){layer=l;eligible=allow;owed=unpaid;best=cost;hot=nullptr;}
  }
 }
 if(hot!=nullptr){
  for(auto z:options){Board t=s;push(t.yes,z,*hot);push(t.no,full^z,*hot);
   if(!refute(t,force,branched,depth+1))return false;}
  return true;
 }
 if(layer<0&&mixed>=3){
   // A feasible completion has one of both Boolean values at any free edge.
   for(int b:array<int,8>{6,7,0,1,2,3,4,5})if(L free=~(s.yes[b]|s.no[b])){
       L bit=free&-free;Board incl=s,excl=s;incl.yes[b]|=bit;excl.no[b]|=bit;
       return refute(incl,force,branched,depth+1)&&refute(excl,force,branched,depth+1);
   }
 }
 if(layer<0)return false;
 for(unsigned mask=eligible;;mask=(mask-1)&eligible){
  if(popcount(mask)==owed){
   auto chosen=force;chosen[layer]|=eligible^mask;
   if(!refute(s,chosen,branched|(1u<<layer),depth+1))return false;
  }
  if(!mask)break;
 }return true;
}
int main(int argc,char**argv){
 init();if(argc>1)depth_limit=atoi(argv[1]);if(argc>2)slack_limit=atoi(argv[2]);if(argc>3)node_limit=atoi(argv[3]);if(argc>4)mixed=atoi(argv[4]);
 if(argc>5)cross_target=atoi(argv[5]);joint_phase=mixed;
 for(auto&r:rows){
  cin>>r.need;for(auto &c:r.cells){
   cin>>c.w;for(auto&x:c.holes)cin>>x;for(auto&x:c.slot)cin>>x;for(auto &x:c.cap)cin>>x;
   for(int q=0;q<5;q++)c.bits[q].initialize(c.slot+8*q);c.hp.initialize(c.holes);
  }
 }
 int ns;cin>>ns;sq.resize(ns);for(auto&q:sq){cin>>q.holes>>q.n;for(int k=0;k<q.n;k++)cin>>q.ids[k];}
 int index,orbit,oldgap;L h;long long total=0,steps=0,labels=0;array<int,64> keep{};
 while(cin>>index>>h>>orbit>>oldgap){
  order.clear();int lowest=100;
  for(int l=0;l<20;l++){
   auto&r=rows[l];auto&v=use[l];v.slack=-r.need;array<int,8> hm;
   for(int j=0;j<8;j++){auto&c=r.cells[j];int m=c.hp.get(h);hm[j]=m;v.slack+=c.cap[m];}
   if(v.slack<=slack_limit){order.push_back(l);for(int j=0;j<8;j++){
     auto&c=r.cells[j];v.cells[j]={&c,&query(c.w,hm[j],c.cap[hm[j]])};}}
   lowest=min(lowest,v.slack);
  }
  assert(lowest==oldgap&&lowest>=0);sort(order.begin(),order.end(),[](int a,int b){return use[a].slack<use[b].slack;});
  body.clear();for(const auto&q:sq)if(!(q.holes&h))body.push_back(q);
  if(joint_phase>=3){
    for(auto&line:common)line.fill(-2);
    for(const auto&q:body){array<int,2> j{};int nj=0,sl=-1;
       for(int c=0;c<q.n;c++){int id=q.ids[c];if(id>=384){assert(nj<2);j[nj++]=id-384;}else sl=id;}
       if(nj!=2)continue;int ax=countr_zero(unsigned(j[0]^j[1]));assert((1<<ax)==(j[0]^j[1]));
       assert(common[j[0]][ax]==-2);common[j[0]][ax]=common[j[1]][ax]=sl;
    }
  }
  Board s{};if(argc>6){for(auto&x:s.yes)cin>>x;for(auto&x:s.no)cin>>x;}
  nodes=0;bool closed=refute(s,array<unsigned char,20>{},0,0);steps+=nodes;total++;peak=max(peak,nodes);
  if(!closed){printf("%d %016" PRIx64 " %d %d\n",index,(uint64_t)h,orbit,lowest);assert(lowest>=0 && size_t(lowest)<keep.size());keep[lowest]++;labels+=orbit;}
 }
 fprintf(stderr,"%lld %lld %d %zu %lld",total,steps,peak,tables.size(),labels);for(auto k:keep)fprintf(stderr," %d",k);fprintf(stderr,"\n");
}

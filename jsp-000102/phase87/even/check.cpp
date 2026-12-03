#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Word=uint64_t;
using G=array<uint32_t,6>;
using Vec=array<int,6>;
using Adj=array<Word,64>;
Word bit(int v){return Word(1)<<v;}
int pop(Word& m){int v=countr_zero(m);m&=m-1;return v;}
int slot(int x,int i){return ((x>>(i+1))<<i)+(x% (1<<i));}
bool has(const G&g,int x,int i){return (g[i]>>slot(x,i))&1;}
Vec quota(const G&g){Vec v;for(int i=0;i<6;i++)v[i]=popcount(g[i]);return v;}
void square_free(const G&g){
 for(int x=0;x<64;x++) for(int i=0;i<6;i++)for(int j=0;j<i;j++)
  if(!(x&(bit(i)|bit(j))))
   assert(!(has(g,x,i)&&has(g,x,j)&&has(g,x^(1<<j),i)&&has(g,x^(1<<i),j)));
}
Adj sheet(const G&g){
 Adj a{};
 for(int v=0;v<64;v++)for(int i=0;i<6;i++)if(has(g,v,i)) a[v]|=bit(v^(1<<i));
 return a;
}
struct Iso {
 Vec p;array<uint32_t,192> dest;
 Iso(Vec q,int t):p(q){
  for(int x=0;x<64;x++){
   int y=t;for(int j=0;j<6;j++)if(x&bit(j))y^=1<<p[j];
   for(int j=0;j<6;j++)if(!(x&bit(j)))
    dest[32*j+slot(x,j)]=uint32_t(1)<<slot(y,p[j]);
  }
 }
 G move(const G&g) const {
  G h{};
  for(int j=0;j<6;j++)for(Word w=g[j];w;)h[p[j]]|=dest[32*j+pop(w)];
  return h;
 }
};
vector<G> bank;
vector<Vec> perms;
const Vec idperm{0,1,2,3,4,5};
bool sends(Vec p,Vec x,Vec y){
 for(int i=0;i<6;i++) if(x[i]!=y[p[i]])return false;
 return true;
}
set<G> sheets(Vec q){
 set<G> oriented,all;
 for(const G&g:bank)for(Vec p:perms)
  if(sends(p,quota(g),q))oriented.insert(Iso(p,0).move(g));
 for(int t=0;t<64;t++){
  Iso shift(idperm,t);
  for(const G&g:oriented)all.insert(shift.move(g));
 }
 return all;
}

// Recompute a disjoint-edge bound from scratch. Start on odd addresses,
// first using each possible free neighbor, then augment until exact or
// until the requested threshold is impossible. No matched pair enters DFS.
Word odd;
int bound(const Adj&a,Word m,int need){
 int left=popcount(m),owner[64];Word unused=m&~odd,work=0;
 if(left<need)return left;
 auto checked=[&](){
  Word claimed=0;
  for(Word w=m&~odd&~unused;w;){
   int y=pop(w),x=owner[y];
   assert(x>=0&&x<64&&(bit(x)&odd&m&a[y]&~claimed));
   claimed|=bit(x);
  }
  assert(left==popcount(m)-popcount(claimed));return left;
 };
 for(Word w=m&odd;w;){
  int x=pop(w);
  if(Word z=a[x]&unused){
   int y=countr_zero(z);unused^=bit(y);owner[y]=x;
   if(--left<need)return checked();
  }else if(a[x]&m)work|=bit(x);
 }
 auto route=[&](auto&&rec,int x,Word& visited)->bool{
  if(Word z=a[x]&unused){
   int y=countr_zero(z);unused^=bit(y);owner[y]=x;return true;
  }
  while(Word z=a[x]&m&~visited){
   int y=countr_zero(z);visited|=bit(y);
   if(rec(rec,owner[y],visited)){owner[y]=x;return true;}
  }
  return false;
 };
 while(work){
  Word seen=0;
  if(route(route,pop(work),seen)&&--left<need)return checked();
 }
 return checked();
}

uint64_t nodes=0;
// Branch at one actual site of highest remaining degree, including or
// excluding it. At an edgeless leaf choose all subsets of required size.
void drop(Word m,Word take,int n,vector<Word>&out){
 if(!n){out.push_back(take);return;}
 while(popcount(m)>=n){int v=pop(m);drop(m,take^bit(v),n-1,out);}
}
void visit(const Adj&a,Word m,Word take,vector<Word>&out){
 nodes++;
 int n=37-popcount(take);
 if(n==0){out.push_back(take);return;}
 if(bound(a,m,n)<n)return;
 int degree=0,best=-1;
 for(Word w=m;w;){
  int x=pop(w),d=popcount(a[x]&m);
  if(d>degree){degree=d;best=x;}
 }
 if(!degree){drop(m,m|take,popcount(m)-n,out);return;}
 m^=bit(best);visit(a,m,take,out);
 visit(a,m&~a[best],take|bit(best),out);
}
int main(int argc,char**argv){
 assert(argc==2);ifstream ledger(argv[1]);assert(ledger);
 for(int x=0;x<64;x++)if(popcount((unsigned)x)%2)odd|=bit(x);
 Vec p=idperm;do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
 int count;cin>>count;bank.resize(count);
 for(auto&g:bank){for(auto&v:g)cin>>v;square_free(g);}
 int id;string line;
 while(cin>>id){
  Vec u,v;for(auto&x:u)cin>>x;for(auto&x:v)cin>>x;
  int n1,n2;cin>>n1>>n2;
  set<G> A=sheets(u),B=sheets(v);assert(A.size()==n1&&B.size()==n2);
  vector<pair<G,Adj>> rhs;
  for(auto g:B){assert(quota(g)==v);rhs.emplace_back(g,sheet(g));}
  vector<Iso> group;
  for(Vec p:perms)if(sends(p,u,u)&&sends(p,v,v))for(int t=0;t<64;t++)group.emplace_back(p,t);
  array<long,65> pre{},pairs{},joins{},extendible{};
  int orba=0;nodes=0;long all_orbits=0;
  while(!A.empty()){
   G a=*A.begin();assert(quota(a)==u);orba++;
   vector<const Iso*> stab;size_t mass=0;
   for(auto &s:group){
    auto g=s.move(a);assert(g>=a);
    mass+=A.erase(g);if(g==a)stab.push_back(&s);
   }
   assert(mass*stab.size()==group.size());
   auto L=sheet(a);
   for(auto&[b,R]:rhs){
    Adj e;for(int x=0;x<64;x++)e[x]=L[x]&R[x];
    int c=bound(e,~Word(0),37);assert(c>=36);pre[c]++;
    if(c<37){
     bool least=true;
     if(stab.size()>1)for(auto s:stab)if(s->move(b)<b){least=false;break;}
     all_orbits+=least;continue;
    }
    bool least=true;int common=0;
    for(auto s:stab){
     auto g=s->move(b);
     least&=g>=b;common+=g==b;
    }
    assert(common==1);
    if(!least)continue;
    all_orbits++;
    assert(getline(ledger,line));istringstream in(line);int i,h,r,j;
    in>>i>>h>>r>>j;assert(in&&i==id&&h==c&&r==stab.size()&&j==1);
    for(G g:{a,b}){square_free(g);for(auto x:g){uint32_t z;in>>z;assert(in&&x==z);}}
    vector<Word> list;visit(e,~Word(0),0,list);sort(list.begin(),list.end());
    assert(!list.empty()&&adjacent_find(list.begin(),list.end())==list.end());
    bool realized=(c==37);
    for(auto t:list){
     Word z;in>>z;assert(in&&z==t&&popcount(t)==37);
     // Recheck transverse squares using physical sites and edge labels.
     Word exposed=~t;
     for(int x=0;x<64;x++)for(int d=0;d<6;d++)if(!(x&bit(d))){
      int y=x+(1<<d);
      if(has(a,x,d)&&has(b,x,d)){
       assert(!(t&bit(x))||!(t&bit(y)));
       if(t&bit(x))exposed&=~bit(y);
       if(t&bit(y))exposed&=~bit(x);
      }
     }
     extendible[c]+=exposed!=0;
     if(c==38 && exposed)realized=true;
     if(c==39)for(Word w=exposed;w;){
      int x=pop(w);if(w&~e[x])realized=true;
     }
    }
    assert(realized);
    in>>ws;assert(in.eof());pairs[c]++;joins[c]+=list.size();
   }
  }
  cout<<id<<" "<<orba<<" "<<B.size();
  for(int i=36;i<=64;i++)cout<<" "<<pre[i];
  cout<<" "<<nodes<<" "<<all_orbits;
  for(int i=37;i<=64;i++)cout<<" "<<pairs[i]<<" "<<joins[i]<<" "<<extendible[i];
  cout<<endl;
 }
 assert(!getline(ledger,line)&&ledger.eof());
}

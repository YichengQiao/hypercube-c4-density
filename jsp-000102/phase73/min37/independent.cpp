#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;using G=array<uint32_t,6>;using Adj=array<unsigned,32>;
using Item=pair<G,W>;
using Masks=pair<G,Item>;
unsigned slot(int x,int i){return (x&((1<<i)-1))|((x>>(i+1))<<i);}
unsigned point(int y,int i){return (y&((1<<i)-1))|((y>>i)<<(i+1));}
struct Action{
   array<int,6> p;array<int,64> t;int inverse=0;
   Action(array<int,6> f,int z):p(f){
      for(int i=0;i<64;i++){
         t[i]=z;for(int d=0;d<6;d++)if(i>>d&1)t[i]^=1<<p[d];
      }
   }
   G push(G x)const{
      G g{};
      for(int i=0;i<6;i++)for(unsigned e=x[i];e;e&=e-1)
         g[p[i]]|=1u<<slot(t[point(countr_zero(e),i)],p[i]);
      return g;
   }
   W move(W v)const{
      W a=0;for(;v;v&=v-1)a|=1ull<<t[countr_zero(v)];return a;
   }
};
vector<Action>T;
G mark(istream&f,int dsize,int size){
    G g;int m=0,j=-1;
    for(int i=0;i<6;i++){
       f>>g[i];m+=popcount(g[i]);if(popcount(g[i])==dsize){assert(j<0);j=i;}
    }
    assert(m==size && j>=0);
    auto a=[&](int x,int i){return g[i]>>slot(x,i)&1;};
    for(int i=0;i<6;i++)for(int d=0;d<i;d++)for(int x=0;x<64;x++)if(!(x&((1<<i)|(1<<d))))
       assert(!a(x,i)||!a(x,d)||!a(x^(1<<i),d)||!a(x^(1<<d),i));
    array<int,6> p{0,1,2,3,4,5};swap(p[5],p[j]);return Action(p,0).push(g);
}
int val(int x,int parity){return x|(((popcount((unsigned)x)&1)^parity)<<5);}
Adj adj(G g){
    Adj y{};for(int x=0;x<32;x++)for(int d=0;d<6;d++)
       if(g[d]>>slot(val(x,1),d)&1)y[x]|=1u<<((x^(1<<d))&31);
    return y;
}
long tests=0,fits=0,sels=0,aligned=0;
set<Masks> actual,legacy;
Item canonical(const vector<int>&k,G g,W z){
    Item best;best.first.fill(UINT_MAX);
    for(int i:k)best=min(best,Item{T[i].push(g),T[i].move(z)});
    return best;
}
void check(G a,G b,Adj x,const Adj&y,const vector<int>&aut){
   tests++;int link[32],match[32];
   unsigned free=~0u,tryx=0;int n=0;
   for(int i=0;i<32;i++){
      x[i]&=y[i];unsigned v=x[i]&free;
      if(v){int k=countr_zero(v);link[k]=i;free^=1u<<k;if(++n>27)return;}
      else tryx|=1u<<i;
   }
   auto augment=[&](auto&&self,int i,unsigned&visited)->bool{
      unsigned opts=x[i]&~visited;
      if(opts&free){int k=countr_zero(opts&free);link[k]=i;free^=1u<<k;return true;}
      while(opts){
         int k=countr_zero(opts);visited|=1u<<k;
         if(self(self,link[k],visited)){link[k]=i;return true;}
         opts&=~visited;
      }
      return false;
   };
   for(;tryx;tryx&=tryx-1){
      unsigned visits=0;if(augment(augment,countr_zero(tryx),visits)&&++n>27)return;
   }
   assert(n==27);fits++;
   memset(match,-1,sizeof(match));
   unsigned pos=0,neg=0,flags=0;unsigned on[32]={},off[32]={};
   for(unsigned m=~free;m;m&=m-1){
      int k=countr_zero(m),i=link[k];assert(match[i]<0 && (x[i]>>k&1));
      match[i]=k;flags|=1u<<i;
   }
   for(int i=0;i<32;i++)for(unsigned v=x[i];v;v&=v-1){
      int k=countr_zero(v);
      if(free>>k&1)pos|=1u<<i;
      else if(match[i]<0)neg|=1u<<link[k];
      else on[link[k]]|=1u<<i;
   }
   for(int j=0;j<32;j++)for(int i=0;i<32;i++)if(on[i]>>j&1)on[i]|=on[j];
   for(int j=0;j<32;j++)for(int i=0;i<32;i++)if(on[i]>>j&1)off[j]|=1u<<i;
   for(int i=0;i<32;i++){
      if(pos>>i&1)pos|=on[i];
      if(neg>>i&1)neg|=off[i];
   }
   assert(!(pos&neg)&&!((pos|neg)&~flags));
   auto branch=[&](auto&&self,unsigned t,unsigned f)->void{
       if(t&f)return;
       unsigned v=flags&~(t|f);
       if(v){int i=countr_zero(v);self(self,t|on[i],f);self(self,t,f|off[i]);return;}
       W Z=~0ull;
       for(unsigned q=t;q;q&=q-1)Z^=1ull<<val(countr_zero(q),1);
       for(unsigned q=f;q;q&=q-1)Z^=1ull<<val(match[countr_zero(q)],0);
       assert(popcount(Z)==37);
       for(int i=0;i<32;i++)if(Z>>val(i,1)&1)for(unsigned r=x[i];r;r&=r-1)assert(!(Z>>val(countr_zero(r),0)&1));
       sels++;actual.emplace(a,canonical(aut,b,Z));
   };
   branch(branch,pos,neg);
}
int main(int argc,char**argv){
   array<int,6> p{0,1,2,3,4,5};map<array<int,64>,int> ids;
   do{for(int z=0;z<64;z++){
     Action a(p,z);ids[a.t]=T.size();T.push_back(a);
   }}while(next_permutation(p.begin(),p.begin()+5));
   for(auto&k:T){array<int,64> inv;for(int i=0;i<64;i++)inv[k.t[i]]=i;k.inverse=ids.at(inv);}
   map<G,vector<Item>> rows;
   if(argc>=2){
      ifstream f(argv[1]);assert(f.good());W h;
      while(f>>h){
        G c,d,q,a,b;for(auto*g:{&c,&d,&q})for(auto&u:*g)f>>u;
        a[5]=~unsigned(h);b[5]=~unsigned(h>>32);
        for(int i=0;i<5;i++){
           a[i]=(c[i]&65535u)|(d[i]<<16);b[i]=(c[i]>>16)|(d[i]&~65535u);
        }
        rows[a].emplace_back(b,W(c[5])|(W(d[5])<<32));
      }
   }
   int n;cin>>n;set<G> low;map<G,Adj> high,visited;
   while(n--){G a=mark(cin,26,130);assert(low.insert(a).second);}
   cin>>n;while(n--){
       G b=mark(cin,25,132);for(auto&t:T){auto c=t.push(b);high[c]=adj(c);}
   }
   vector<pair<G,Adj>> other(high.begin(),high.end());
   long labelled=0;
   for(auto a:low){
       map<G,vector<int>> back;vector<int>aut;
       for(int j=0;j<int(T.size());j++){
          auto c=T[j].push(a);
          if(low.count(c)){assert(a==c);aut.push_back(j);}
          if(rows.count(c))back[c].push_back(T[j].inverse);
       }
       assert(!aut.empty());labelled+=T.size()/aut.size();
       for(auto&[x,v]:back){
         for(auto&[y,z]:rows.at(x)){legacy.emplace(a,canonical(v,y,z));aligned++;}
         rows.erase(x);
       }
       auto v=adj(a);for(const auto&[b,w]:other)check(a,b,v,w,aut);
   }
   assert(rows.empty());if(argc>=2)assert(actual==legacy);
   cerr<<low.size()<<" "<<labelled<<" "<<high.size()<<" "<<tests<<" "<<fits<<" "<<sels<<" "<<actual.size()<<" "<<aligned<<"\n";
   for(auto [a,r]:actual){
      auto [b,z]=r;
      W h=unsigned(~a[5])|(W(unsigned(~b[5]))<<32);
      cout<<h;
      for(int s=0;s<2;s++){
         for(int i=0;i<5;i++)cout<<" "<<((a[i]>>(16*s)&65535u)|((b[i]>>(16*s))<<16));
         cout<<" "<<unsigned(z>>(32*s));
      }
      for(int i=0;i<5;i++)cout<<" "<<(popcount(a[i])+popcount(b[i]));
      cout<<" 37\n";
   }
}

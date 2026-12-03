#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;
using G=array<unsigned,6>;using V=G;using W=uint64_t;
using Img=array<int,64>;
using Sig=array<int,7>;
using Move=pair<V,Img>; // p sends new coordinate index to old
int id(int x,int d){return _pext_u32(x,63-(1<<d));}
int at(G s,int x,int d){return s[d]>>id(x,d)&1;}
Move mk(V p,int t){
   Img f{};for(int x=0;x<64;x++)for(int d=0;d<6;d++)f[x]|=((x^t)>>p[d]&1)<<d;
   return {p,f};
}
G push(G s,const Move&k){
  G g{};
  for(int d=0;d<6;d++)for(unsigned t=s[k.first[d]];t;t&=t-1){
     int x=_pdep_u32(countr_zero(t),63-(1<<k.first[d]));
     g[d]|=1u<<id(k.second[x],d);
  }
  return g;
}
V transport(V q,V p){V y;for(int j=0;j<6;j++)y[j]=q[p[j]];return y;}
pair<G,V> canon(G g,V q,Move& chosen,bool fix){
  Sig data[64]{};int side[6][2]={};
  for(int x=0;x<64;x++)for(int d=0;d<6;d++)data[x][6]+=at(g,x,d);
  for(int d=0;d<6;d++)for(int x=0;x<64;x++)
     side[d][x>>d&1]+=data[x][6]-at(g,x,d);
  Sig minKey;minKey.fill(INT_MAX);vector<int> origins;
  for(int x=0;x<64;x++){
     for(int d=0;d<6;d++)data[x][d]=((popcount(g[d])*256+side[d][x>>d&1])*8+data[x^(1<<d)][6])*2+at(g,x,d);
     auto t=data[x];sort(t.begin(),t.end()-1-fix);
     if(t<minKey){minKey=t;origins.clear();}
     if(t==minKey)origins.push_back(x);
  }
  pair<G,V> best;best.first.fill(~0u);
  for(int x:origins){
    V p{0,1,2,3,4,5}; stable_sort(p.begin(),p.end()-fix,[&](int i,int j){return data[x][i]<data[x][j];});
    int start[6]={};for(int j=1;j<6;j++)start[j]=data[x][p[j-1]]==data[x][p[j]]?start[j-1]:j;
    do{
       auto k=mk(p,x);auto val=make_pair(push(g,k),transport(q,p));
       if(val<best){best=val;chosen=k;}
       int j=5-fix;while(j>=0 && !next_permutation(p.begin()+start[j],p.begin()+j+1))j=start[j]-1;
       if(j<0)break;
    }while(true);
  }
  return best;
}
W image(W h,const Move&k){
   W ans=0;for(W v=h;v;v&=v-1)ans|=1ull<<k.second[countr_zero(v)];return ans;
}
map<W,vector<Move>> moves;
vector<Move>& frame(W h){
  if(moves.contains(h))return moves[h];
  int s=0;for(int d=0;d<6;d++){
     int n=0;for(int x=0;x<64;x++)if((x>>d&1)&&(h>>x&1))n++;
     if(n>6)s|=1<<d;
  }
  vector<Move> m;W best=~0ull;V p{0,1,2,3,4,5};
  do{auto k=mk(p,s);W y=image(h,k);
     if(y<best)best=y,m.clear();
     if(y==best)m.push_back(k);
  }while(next_permutation(p.begin(),p.begin()+5));
  moves[h]=m;return moves[h];
}
void audit(W h,G a,G b,V q){
   assert(popcount(h)==13);
   for(int i=0;i<6;i++){
      assert(popcount(a[i])+popcount(b[i])==q[i]);
      for(int x=0;x<64;x++)if(!(x>>i&1)) assert((h>>x&1)||(h>>(x^(1<<i))&1)||!at(a,x,i)||!at(b,x,i));
   }
   for(G g:{a,b})for(int d=0;d<6;d++)for(int j=0;j<d;j++)for(int x=0;x<64;x++)if(!(x>>d&1)&&!(x>>j&1))
      assert(!at(g,x,d)||!at(g,x,j)||!at(g,x^(1<<d),j)||!at(g,x^(1<<j),d));
}
void show(G g){for(auto x:g)cout<<' '<<x;}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);W h;G a,b,q;int i=0;
 set<tuple<W,G,G>>seen;set<G> single[2];set<pair<G,V>> scores[2];
 while(cin>>h){
   for(G*p:{&a,&b,&q})for(auto&z:*p)cin>>z;audit(h,a,b,q);i++;
   tuple<W,G,G> key{~0ull,a,b};
   for(auto&k:frame(h)){
       G c=push(a,k),d=push(b,k);if(c>d)swap(c,d);
       key=min(key,make_tuple(image(h,k),c,d));
   }
   if(!seen.insert(key).second)continue;
   cout<<"R "<<i-1<<'\n';
   for(int side=0;side<=1;side++)for(int fix=0;fix<=1;fix++){
     Move k;auto r=canon(side?b:a,q,k,fix);
     scores[fix].insert(r);single[fix].insert(r.first);
     if(!fix){cout<<"S "<<i-1<<" "<<side;show(r.first);show(r.second);show(k.first);cout<<" "<<k.second[0]<<'\n';}
   }
 }
 cerr<<i<<' '<<seen.size()<<' '<<single[0].size()<<' '<<scores[0].size()<<' '<<single[1].size()<<' '<<scores[1].size()<<'\n';
}

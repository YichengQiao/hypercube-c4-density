// Verify every proposed board independently. Identify the required translation
// from the XOR of all 13 holes. Search every permitted ordering and sheet swap.
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t; using W=uint64_t;
using Q=array<unsigned,6>;using Raw=array<U,12>;
using Key=pair<W,Q>;
struct Row{Key k;Raw w;bool read(istream&f){
  if(!(f>>k.first))return false;
  for(auto&e:w)f>>e;for(auto&e:k.second)f>>e;
  assert(f&&popcount(k.first)==13);return true;
}};
struct Move{unsigned char source[6][32];Q p;};
int parity(W h){int v=0;for(;h;h&=h-1)v^=countr_zero(h);return v;}
vector<Move> lifts(Key original,Key smaller){
  vector<Move> all;
  Q p={0,1,2,3,4,5};
  do{
    bool ok=true;for(int i=0;i<6;i++)if(smaller.second[i]!=original.second[p[i]])ok=false;
    if(!ok)continue;
    int table[64]={};for(unsigned v=1;v<64;++v)table[v]=table[v&(v-1)]^(1<<p[countr_zero(v)]);
    int t=table[parity(smaller.first)]^parity(original.first);
    W image=0;
    for(W h=smaller.first;h;h&=h-1)image|=1ull<<(table[countr_zero(h)]^t);
    if(image!=original.first)continue;
    Move a{};a.p=p;
    // Edge slots are determined by the order of their lower endpoints.
    for(int j=0;j<6;j++){int n=0;
      for(int x=0;x<64;++x)if(!(x>>j&1)){
        int v=table[x]^t,slot=0,d=0;
        for(int k=0;k<6;++k)if(k!=int(p[j]))slot|=(v>>k&1)<<(d++);
        a.source[j][n++]=slot;
      }
    }
    all.push_back(a);
  }while(next_permutation(p.begin(),p.end()-1));
  return all;
}
bool contains(const Row&big,const Row&small,const Move&a,int sw){
  for(int d=0;d<6;++d)for(int i=0;i<2;i++){
    auto word=big.w[(i^sw)*6+a.p[d]];
    for(U w=small.w[i*6+d];w;w&=w-1)if(!(word>>a.source[d][countr_zero(w)]&1))return false;
  }
  return true;
}
int main(int argc,char **argv){
  ifstream a(argv[1]),b(argv[2]),c(argv[3]);
  vector<Row> hist;Row r;while(r.read(a))hist.push_back(r);
  vector<bool> done(hist.size());map<pair<Key,Key>,vector<Move>> cache;
  string l;int total=0,maxgap=0;
  while(r.read(b)){
    total++;int gap=247;for(U u:r.w)gap-=popcount(u);
    maxgap=max(maxgap,gap);
    assert(getline(c,l));istringstream s(l);int id,n=0;
    while(s>>id){
       ++n;assert(0<=id && id<int(hist.size()) && !done[id]);done[id]=true;
       Row v=hist[id];auto k=make_pair(v.k,r.k);auto&ms=cache[k];
       if(ms.empty())ms=lifts(v.k,r.k);
       bool ok=false;
       for(const auto&m:ms)if(contains(v,r,m,0)||contains(v,r,m,1)){ok=true;break;}
       assert(ok);
    }
    assert(n>0);
  }
  assert(!getline(c,l)&&count(done.begin(),done.end(),true)==hist.size());
  cout<<total<<" "<<hist.size()<<" "<<maxgap<<" "<<cache.size()<<"\n";
}

#include "../../phase80/broad/geometry.hpp"
#include <unordered_set>
#include <cstdint>
int pc(int x){return popcount((unsigned)x);}
int main(){
 geometry();int w[15];long N=0,G=0;
 unordered_set<string> signatures;
 while(cin>>w[0]){
  for(int i=1;i<15;i++)cin>>w[i];
  int st[256]={};uint8_t fbits[16384]={};
  for(int e:w){
    st[e/8]^=1<<(e%8);st[endv(e)]^=1<<(e%8);
    for(int f:squares[e])fbits[f]^=1;
  }
  ++N;
  int hit[2048]={},dir[8]={},side[8]={};
  vector<pair<int,int>> faces;
  for(int e:w)for(int f:squares[e])if(fbits[f]){
    fbits[f]=0;
    int a=f/2048,b=f/256%8,o=f%256;
    faces.emplace_back(o,(1<<a)|(1<<b));
    dir[a]++;dir[b]++;
    for(int i=0;i<8;i++)side[i]+=o>>i&1;
    for(int q:{edge(o,a),edge(o,b),edge(o^(1<<a),b),edge(o^(1<<b),a)})hit[q]++;
  }
  assert(faces.size()==53);
  vector<int>sites;
  int bad[256]={};
  for(int u=0;u<256;u++)if(pc(st[u])>=2){
    sites.push_back(u);
    for(int d=0;d<8;d++)if(hit[edge(u,d)]==7)bad[u]|=1<<d;
  }
  int sub[4],mask[4]={};
  auto rec=[&](auto&&self,int at,int h,int sum)->bool{
     for(int n=at;n<int(sites.size());n++){
       int q=sub[h]=sites[n],adj=0;
       for(int i=0;i<h;i++)if(pc(q^sub[i])==1){
            adj|=q^sub[i];mask[i]|=q^sub[i];
       }
       mask[h]=adj;
       int delta=sum+4-pc(st[q])-pc(adj)+2*pc(st[q]&adj);
       if(delta<0)return false;
       if(delta==0)for(int i=0;i<=h;i++){
           if(bad[sub[i]]&~mask[i])return false;
       }
       if(h<3&&delta<=4&&!self(self,n+1,h+1,delta))return false;
       for(int i=0;i<h;i++)if(pc(q^sub[i])==1)mask[i]^=q^sub[i];
     }
     return true;
  };
  if(!rec(rec,0,0,0))continue;
  ++G;
  // Every retained signature is a genuine isometric image.
  // Incomplete tie breaking can only retain extra representatives.
  int m=0;array<array<uint64_t,4>,8> order;
  uint64_t label[8],tag[8][2]={};
  for(int i=0;i<8;i++)label[i]=64*dir[i]+min(side[i],53-dir[i]-side[i]);
  for(auto [x,u]:faces){
     auto a=label[countr_zero(unsigned(u))],b=label[countr_zero(unsigned(u&(u-1)))];
     uint64_t h=4096*min(a,b)+max(a,b);
     h=(h^(h>>30))*0xbf58476d1ce4e5b9ULL;
     h=(h^(h>>27))*0x94d049bb133111ebULL;
     for(int q=u^255;q;q&=q-1){
        int k=countr_zero(unsigned(q));tag[k][(x>>k)&1]+=h;
     }
  }
  for(int i=0;i<8;i++){
     auto a=tag[i][0],b=tag[i][1];
     if(a>b)m|=1<<i;
     order[i]={label[i],min(a,b),max(a,b),uint64_t(i)};
  }
  sort(order.begin(),order.end());int mv[256]={};
  for(int i=0;i<8;i++)mv[1<<order[i][3]]=1<<i;
  for(int i=1;i<256;i++)mv[i]=mv[i&(i-1)]|mv[i&-i];
  array<uint16_t,53>C;int j=0;
  for(auto[x,u]:faces)C[j++]=256*mv[(x^m)&~u]+mv[u];
  sort(C.begin(),C.end());
  if(!signatures.insert(string((char*)C.data(),106)).second)continue;
  for(int e:w)cout<<e<<" ";cout<<"\n";
 }
 cerr<<N<<" "<<G<<" "<<signatures.size()<<endl;
}

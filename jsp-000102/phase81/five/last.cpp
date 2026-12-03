#include "../../phase80/broad/geometry.hpp"
#include <fstream>
int main(int argc,char**argv){
 geometry();
 int z=atoi(argv[1]),x=atoi(argv[2]),y=15-z-x;
 int vmin=atoi(argv[4]),lo=(15-vmin)/2;assert(z==0||z==1);
 ifstream src(argv[3]);assert(src.good());
 Shape a(x),b(y); Shapes rooted,words;
 while(src>>a[0]){
  for(int i=1;i<x;i++)src>>a[i];
  array<int,7>p;iota(p.begin(),p.end(),0);
  do{
   int mv[128]={};
   for(int k=1;k<128;k++)mv[k]=mv[k&(k-1)]^(1<<p[countr_zero(unsigned(k))]);
   for(int e:a)if(!p[e%8])for(int u:{e/8,endv(e)}){
     Shape r;for(int f:a)r.push_back(edge(mv[(f/8)^u],p[f%8]));
     sort(r.begin(),r.end());assert(!r[0]);rooted.insert(r);
   }
  }while(next_permutation(p.begin(),p.end()));
 }
 vector<const Shape*>index[1024];
 for(auto&r:rooted)for(int f:r)if(f)index[f].push_back(&r);
 cerr<<"anchored "<<rooted.size()<<endl;
 long num=0,pass=0,comparisons=0;
 while(cin>>b[0]){
  for(int i=1;i<y;i++)cin>>b[i];
  unsigned char parity[16384]={},da[128]={},db[128]={},bc[1024]={};
  int L[8]={};
  Shape w;
  auto flip=[&](int e){
    for(int f:squares[e]){int d=(parity[f]^=1)?1:-1;
       L[f/256%8]+=d;L[f/2048]+=d;}
  };
  for(int e:b){bc[e]=1;db[e/8]|=1<<(e%8);db[endv(e)]|=1<<(e%8);w.push_back(1024+e);flip(w.back());}
  auto test=[&](){
     ++num;
     assert(L[7]==vmin&&accumulate(L,L+8,0)==106);
     if(*min_element(L,L+8)<vmin)return;
     for(int a:w){bool hit=false;for(int f:squares[a])hit|=!parity[f];if(!hit)return;}
     int sums[256]={};
     for(int e:w){sums[e/8]|=1<<(e%8);sums[endv(e)]|=1<<(e%8);}
     for(int t=0;t<256;t++)if(popcount(unsigned(sums[t]))==4){
        for(int i=0;i<8;i++)if(!(sums[t]>>i&1)){
           if(popcount(unsigned(sums[t^(1<<i)]))==4)return;
           bool hit=false;for(int f:squares[edge(t,i)])hit|=!parity[f];if(!hit)return;
        }
     }
     for(int k=0;k<7;k++)if(L[k]<=9){
        int w0=0,w1=0;
        for(int e:w)if(e%8!=k) {
           if((e/8)>>k&1)w1++;else w0++;
        }
        if(2*min(w0,w1)+L[k]<15)return;
     }
     ++pass; words.insert(canonical(w));
  };
  for(int e:b){
   int inv[1024],fwd[1024],i=e%8;
   for(int r:all_edges)if(endv(r)<128){
      int k=r%8,v=r/8;
      if(1&((v>>i)^v))v^=(1<<i)^1;
      int h=edge(v^(e/8),k==0?i:k==i?0:k);
      inv[h]=r;fwd[r]=h;
   }
   for(int f:b)if(f>e)for(const auto* p:index[inv[f]]){
      ++comparisons;
      int u=0,n=0;
      for(int r:*p){
         int h=fwd[r];a[n++]=h;
         if(bc[h]){
            if(h!=e&&h<f){u=-1;break;}
            u++;
         }
      }
      if(z?u<lo-1||u>lo+2:u!=lo)continue;
      vector<int>sites;
      if(z){
        for(int r:a){da[r/8]|=1<<(r%8);da[endv(r)]|=1<<(r%8);}
        auto ok=[&](int k){
          if(popcount(unsigned(da[k]^db[k]))==lo+3-u&&popcount(db[k])<=2&&popcount(da[k])<=2)sites.push_back(k);
        };
        if(u<=lo){
          for(int r:a)for(int k:{r/8,endv(r)})if(!((da[k])&((1<<(r%8))-1)))ok(k);
        }else for(int k=0;k<128;k++)ok(k);
        for(int r:a)da[r/8]=da[endv(r)]=0;
        if(sites.empty())continue;
      }
      for(int r:a){w.push_back(r);flip(r);}
      if(!z)test();else for(int k:sites){
          w.push_back(edge(k,7));flip(w.back());test();flip(w.back());w.pop_back();
      }
      for(int r:a){flip(r);w.pop_back();}
   }
  }
 }
 cerr<<"count "<<comparisons<<" "<<num<<" "<<pass<<" "<<words.size()<<endl;
 for(auto&w:words){for(int e:w)cout<<e<<" ";cout<<"\n";}
}

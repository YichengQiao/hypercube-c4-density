#include "../../phase80/broad/geometry.hpp"
int pc(int n){return popcount((unsigned)n);}
int main(int argc,char**argv){
 geometry();
 array<int,8>B;
 Shapes projection,words;
 long shores[7]={},reps[7]={},Count[7]={},nn=0;
 while(cin>>B[0]){
  for(int i=1;i<8;i++)cin>>B[i];
  int D[128]={};
  for(int i=0;i<8;i++){int e=B[i];D[e/8]|=1<<i;D[endv(e)]|=1<<i;}
  for(int x=0;x<128;x++)for(int y=0;y<x;y++)for(int z=0;z<y;z++){
    int h=pc(D[x]^D[y]^D[z]);if(h<6)continue;
    int lens[3]={pc(x^y),pc(y^z),pc(z^x)};
    sort(lens,lens+3);int d=lens[0]==1?lens[1]:0;
    int n=29-2*(h+(lens[0]==1)+(lens[1]==1));
    if(n!=11&&n!=13)continue;
    shores[d]++;
    set<int> E(B.begin(),B.end());
    for(int u:{x,y,z})for(int j=0;j<7;j++){
       int e=edge(u,j); if(!E.erase(e))E.insert(e);
    }
    Shape H(E.begin(),E.end());assert(H.size()==unsigned(n));
    if(!projection.insert(canonical(H)).second)continue;
    reps[d]++;
    Shape w;for(int e:B)w.push_back(1024+e);for(int u:{x,y,z})w.push_back(edge(u,7));
    unsigned char cnt[16384]={};int L[8]={};
    auto toggle=[&](int e){
      for(int f:squares[e]){
        int change=(cnt[f]^=1)?1:-1;
        L[f/256/8]+=change;L[f/256%8]+=change;
      }
    };
    for(int e:w)toggle(e);
    auto test=[&](int v){
      w.push_back(v);toggle(v);
      assert(L[7]==9);
      int D=accumulate(L,L+8,0);
      if(D==106&&*min_element(L,L+8)==9){
         bool ok=true;
         for(int e:w){
            int b=7;for(int f:squares[e])b-=cnt[f];
            if(!b){ok=false;break;}
         }
         if(ok){
            unsigned char deg[256]={};for(int e:w){deg[e/8]++;deg[endv(e)]++;}
            for(int x=0;x<256&&ok;x++)if(deg[x]>=4){
               if(deg[x]>4)ok=false;
               for(int j=0;j<8;j++){
                  int b=7;for(int f:squares[edge(x,j)])b-=cnt[f];
                  if(!b)ok=false;
               }
            }
         }
         if(ok){Count[d]++;words.insert(canonical(w));}
      }
      toggle(v);w.pop_back();
    };
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
      for(int u:{i,j,k}){toggle(H[u]);w.push_back(H[u]);}
      if(n==13){for(int l=0;l<k;l++)test(H[l]);}
      else{
        set<int> extra;
        for(int u:{i,j,k})for(int a:neighbors[H[u]])if(endv(a)<128&&!E.count(a))extra.insert(a);
        for(int a:extra)test(a);
      }
      for(int u:{i,j,k}){toggle(H[u]);w.pop_back();}
    }
  }
  nn++;
 }
 cerr<<nn<<" "<<projection.size()<<" "<<words.size()<<endl;
 for(int i=0;i<7;i++)cerr<<i<<" "<<shores[i]<<" "<<reps[i]<<" "<<Count[i]<<endl;
 for(auto&s:words){for(int e:s)cout<<e<<" ";cout<<endl;}
}

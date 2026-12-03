// Independent radial / tangential selection, with physical cube incidence masks.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Edges=vector<int>;
int top(int e){return e/8+(1<<(e&7));}
int ed(int x,int j){return (x&~(1<<j))*8+j;}
Edges horiz,faces[2048];
int diag[1792],num=0;
void geom(){
 for(int i=0;i<8;i++)for(int x=0;x<256;x++)if(!(x>>i&1)){
   if(x<128&&i<7)horiz.push_back(ed(x,i));
   for(int j=i+1;j<8;j++)if(!(x>>j&1)){
     diag[num]=(1<<i)|(1<<j);
     for(int e:{ed(x,i),ed(x,j),ed(x+(1<<i),j),ed(x+(1<<j),i)})faces[e].push_back(num);
     ++num;
   }
 }
 assert(num==1792);
}
int main(int argc,char**argv){
 geom();
 int z=atoi(argv[1]),m=atoi(argv[2]),need=atoi(argv[3]),n=15-z-m;
 Edges B(m);
 vector<Edges> shores;
 for(int x=0;x<128;x++)if(z==1)shores.push_back({x});else{
    for(int i=0;i<7;i++){
       int y=x^(1<<i);
       if(z==2&&y>x)shores.push_back({x,y});
       if(z==3)for(int j=0;j<i;j++)shores.push_back({x,y,x^(1<<j)});
    }
 }
 while(cin>>B[0]){
   for(int i=1;i<m;i++)cin>>B[i];
   int d[128]={};bool eB[1024]={},odd[1792]={};int h=0;
   for(int e:B){
     d[e/8]++;d[top(e)]++;eB[e]=true;
     for(int k:faces[e])if(diag[k]<128)h+=(odd[k]=!odd[k])?1:-1;
   }
   if(h+need!=52)continue;
   for(auto&S:shores){
      int bs=0;bool bad=false;
      for(int x:S){bs+=d[x];if(d[x]>2)bad=true;}
      int J=(7*z-2*(z-1)+m+n-5)/2;
      if(bad||bs+n<J)continue;
      bool inside[128]={},rad[1024]={};
      int lim[128];
      fill(lim,lim+128,n==6?3:4);
      for(int x:S){inside[x]=true;lim[x]=2;}
      Edges R,C,F;
      for(int x:S)for(int j=0;j<7;j++)if(!inside[x^(1<<j)]){
         int e=ed(x,j);R.push_back(e);rad[e]=true;
      }
      int rb=0;
      for(int e:B)if(rad[e])rb++;else C.push_back(e);
      if(rb+n<J)continue;
      if(rb+n>J)for(int e:horiz)if(!rad[e]&&!eB[e])F.push_back(e);
      Edges A;
      unsigned char low[1792]={};int weight=0;
      auto flip=[&](int e){
          for(int k:faces[e])if(diag[k]<128)weight+=(low[k]^=1)?1:-1;
      };
      auto emit=[&](){
         if(weight!=need)return;
         Edges w=A;
         for(int e:B)w.push_back(e+1024);
         for(int x:S)w.push_back(ed(x,7));
         unsigned char tmp[1792]={};int v[8]={},split[8][2]={};
         for(int e:w){
           for(int f:faces[e]){
             int x=(tmp[f]^=1)?1:-1;
             v[countr_zero(unsigned(diag[f]))]+=x;
             v[bit_width(unsigned(diag[f]))-1]+=x;
           }
           for(int i=0;i<8;i++)if(i!=(e&7))split[i][e>>(i+3)&1]++;
         }
         assert(v[7]==5);
         for(int i=0;i<8;i++)if(v[i]<5||v[i]+2*min(split[i][0],split[i][1])<15)return;
         sort(w.begin(),w.end());for(int e:w)cout<<e<<' ';cout<<'\n';
      };
      // a radial edits, c of them common. Then q=J-rb-a+c
      // common nonradial edits are necessary and sufficient for v=5.
      auto rec=[&](auto&&self,int part,int at,int left,int common)->void{
          if(abs(weight-need)>6*(n-int(A.size())))return;
          if(!left){
             if(part==0){
                int q=J-rb-int(A.size())+common;
                if(q<0||q>int(C.size())||q>n-int(A.size()))return;
                self(self,1,0,q,common);
             }else if(part==1)self(self,2,0,n-int(A.size()),common);
             else emit();
             return;
          }
          auto&set=part==0?R:part==1?C:F;
          for(int j=at;j+left<=int(set.size());j++){
             int e=set[j],x=e/8,y=top(e);
             int c=common+int(!part&&eB[e]);
             if(!lim[x]||!lim[y]||c>rb+n-J)continue;
             lim[x]--;lim[y]--; A.push_back(e);flip(e);
             self(self,part,j+1,left-1,c);
             lim[x]++;lim[y]++; A.pop_back();flip(e);
          }
      };
      for(int a=max(0,J-m);a<=2*z;a++)rec(rec,0,0,a,0);
   }
 }
}

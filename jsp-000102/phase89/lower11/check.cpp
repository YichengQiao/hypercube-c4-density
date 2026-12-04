// Independent exhaustive placement in the original seven-cube coordinates.
#include<array>
#include<iostream>
#include<vector>
#include<algorithm>
#include<cassert>
using namespace std;
struct Face{int i,j,x;};vector<Face>faces;
vector<int>slots,F[2048];
int endp(int e){return e/8+(1<<(e%8));}
int main(int argc,char**argv){
  int m=atoi(argv[2]),n=14-m,a=atoi(argv[3]);
  for(int x=0;x<256;x++)for(int i=0;i<8;i++)if(!(x>>i&1)){
    if(x<128&&i<7)slots.push_back(8*x+i);
    for(int j=0;j<i;j++)if(!(x>>j&1)){
       for(int e:{8*x+i,8*(x+(1<<j))+i,8*x+j,8*(x+(1<<i))+j})F[e].push_back(faces.size());
       faces.push_back({i,j,x});
    }
  }
  assert(faces.size()==1792&&slots.size()==448);
  int w[15];unsigned char Y[1792]={};int inc[8]={},L[8][2]={},deg[128]={},score=0;
  auto move=[&](int e,int z){
    if(e%8!=7&&e<1024)deg[e/8]+=z,deg[endp(e)]+=z;
    for(int i=0;i<8;i++)if(i!=e%8)L[i][e>>(i+3)&1]+=z;
    for(int f:F[e]){
       auto[i,j,x]=faces[f];int k=1-2*Y[f];Y[f]^=1;inc[i]+=k;inc[j]+=k;
       if(i!=7&&x<128)score+=k;
    }
  };
  while(cin>>w[0]){
    for(int i=1;i<m;i++)cin>>w[i];
    bool b[1024]={};int B[128]={};
    for(int i=0;i<m;i++){
       int e=w[i];b[e]=1;B[e/8]++;B[endp(e)]++;
       w[i]+=1024;move(w[i],1);
    }
    for(int r=0;r<128;r++)if(B[r]<=2){
       vector<int>H,O;
       for(int e:slots)(b[e] ^ (r==e/8||r==endp(e))?H:O).push_back(e);
       int outside=(11+n-int(H.size()))/2;
       if(outside<0)continue;
       assert(outside<=1);
       move(w[m]=8*r+7,1);
       auto check=[&](){
          if(score!=a||deg[r]>2)return;
          for(int i=0;i<8;i++){
             int l=L[i][0],k=L[i][1],u=min(l,k);
             if(inc[i]<11||inc[i]+2*u<15)return;
             if(inc[i]==11&&(l+k==15||(l+k==14&&u<n)))return;
          }
          int N[8][2]={};
          for(int e:w){
             if(e<1024&&e%8!=7)
               for(int v:{e/8,endp(e)})if(deg[v]+B[v]>=8)return;
             int good=0;
             for(int f:F[e])if(!Y[f]){
                auto[i,j,x]=faces[f];int k=i==e%8?j:i;N[k][e>>(k+3)&1]++;good++;
             }
             if(!good)return;
          }
          for(int i=0;i<8;i++)if(inc[i]+2*min(N[i][0],N[i][1])<(inc[i]==11?17:15))return;
          for(int e:w)cout<<e<<" ";cout<<"\n";
       };
       auto rec=[&](auto&&self,int count,int start)->void{
           if(count==n){check();return;}
           int bound=(n-count)*(count+n-1);
           if(score+6*(n-count)-bound>a)return;
           bool last=count==n-1&&outside;
           auto&V=last?O:H;
           for(int k=last?0:start;k<int(V.size());k++){
              int e=V[k];
              if(last){
                 int v=score+6;for(int f:F[e])if(faces[f].i!=7)v-=2*Y[f];
                 if(v!=a)continue;
              }
              move(w[m+1+count]=e,1);self(self,count+1,k+1);move(e,-1);
           }
       };rec(rec,0,0);move(w[m],-1);
    }
    for(int i=0;i<m;i++)move(w[i],-1);
  }
}

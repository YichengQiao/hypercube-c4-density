#include<bits/stdc++.h>
using namespace std;
inline int q(int d){return(d-5)*(d-6)/2;}
int cost(int a,int b,int c){
// Three known edges: opposite b,c; fourth equals a xor b xor c.
 if(a&&b&&c)return -1000;
 if(b!=c)return 0;
 return !a&&!b?1:-1;
}
int f[2][5][5][4][3];
int mid[2][5][5][4];
using Row=array<int,16>;
int pc(int x){return popcount((unsigned)x);}
int main(){
 for(int h=0;h<=1;h++)for(int c=0;c<=4;c++)for(int d=0;d<=4;d++)for(int B=0;B<=3;B++){
   mid[h][c][d][B]=-q(d+h+B)-q(clamp(5,c+h,c+h+3));
   for(int t=0;t<=2;t++){
      int best=-10000;
      for(int x=0;x<8;x++)for(int y=0;y<8;y++){
         int score=-q(c+h+pc(x))-q(d+h+pc(y));
         for(int j=0;j<3;j++){
            score+=cost(h,(x>>j)&1,(y>>j)&1);
            if(t<2)score+=cost(t,j<B,(y>>j)&1);
         }
         best=max(best,score);
      }
      f[h][c][d][B][t]=best;
   }
 }
 vector<Row> stars(32768),degree(32768);
 for(int w=0;w<32768;w++)for(int x=0;x<16;x++){
   for(int j=0;j<4;j++){
      int y=x^(1<<j);
      int b=((w>>x)^(w>>y)^pc(x&((1<<j)-1)))&1;
      stars[w][x]|=b<<j;
   }
   degree[w][x]=pc(stars[w][x]);
 }
 vector<Row> maps;vector<int> p{0,1,2,3};
 do{Row r{};for(int x=0;x<16;x++)for(int j=0;j<4;j++)r[x]|=((x>>j)&1)<<p[j];
    maps.push_back(r);}while(next_permutation(p.begin(),p.end()));
 long count=0,n=0;int high=-1000;
 for(int a=0;a<32768;a++){
   bool least=true;
   for(auto &r:maps){
      Row image{};for(int x=0;x<16;x++)image[r[x]]=r[stars[a][x]];
      if(image<stars[a]){least=false;break;}
   }
   if(!least)continue;
   ++count;
   for(int b=0;b<32768;b++)for(int h=0;h<=1;h++){
     int v=a^b^0x6996^(h*65535);
     int sub=0;
     for(int x:{0,1,2,3,4,5,6,8,9,10,12})
       sub+=f[(v>>x)&1][degree[a][x]][degree[b][x]][0][2];
     for(int B=0;B<=3;B++){
        int val=sub+mid[h][degree[a][15]][degree[b][15]][B];
        for(int i=0;i<4;i++){
            int x=15^(1<<i);
            val+=f[(v>>x)&1][degree[a][x]][degree[b][x]][B][(stars[b][15]>>i)&1];
        }
        high=max(high,val);
        if(val>=1){++n;cout<<a<<" "<<b<<" "<<h<<" "<<B<<" "<<val<<"\n";}
     }
   }
 }
 cerr<<count<<" "<<high<<" "<<n<<endl;
}

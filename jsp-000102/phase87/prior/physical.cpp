// Independent physical incidence enumeration, with axis 7 as the cut.
#include <array>
#include <vector>
#include <cassert>
#include <iostream>
#include <algorithm>
using namespace std;
struct Face{int x,i,j;};
int main(int argc,char**argv){
    assert(argc==3);int m=stoi(argv[1]),a=stoi(argv[2]);
    vector<Face>F;array<vector<int>,2048>E;
    for(int x=0;x<256;x++)for(int i=0;i<8;i++)for(int j=0;j<i;j++)
        if((x&((1<<i)|(1<<j)))==0){
            for(int e:{8*x+i,8*x+j,8*(x+(1<<i))+j,8*(x+(1<<j))+i})
                E[e].push_back(F.size());
            F.push_back({x,i,j});
        }
    assert(F.size()==1792);ios::sync_with_stdio(false);cin.tie(nullptr);
    int rows=0,p=0,ties=0,v[15];
    while(cin>>v[0]){
       bool used[2048]={};unsigned char hit[1792]={};int D[8]={},n[2]={},A[2]={},deg[256]={};
       for(int j=0;j<15;j++){
           if(j)cin>>v[j];
           int e=v[j];assert(cin&&0<=e&&e<2048&&!used[e]&&E[e].size()==7&&e%8!=7);
           used[e]=true;n[e/1024]++;
           deg[e/8]++;deg[(e/8)^(1<<(e%8))]++;
           for(int f:E[e]){
               int s=1-2*(hit[f]++%2);D[F[f].i]+=s;D[F[f].j]+=s;
               if(F[f].i!=7)A[F[f].x/128]+=s;
           }
       }
       assert(min(n[0],n[1])==m && A[n[1]==m]==a && A[0]+A[1]==52);
       assert(D[7]==5 && *min_element(D,D+8)==5);
       int high=*max_element(deg,deg+256);assert(high<=4);ties+=high==4;
       int zero=0;
       for(int e:v){bool b=true;for(int f:E[e])if(hit[f]%2==0)b=false;zero+=b;}
       if(a!=20||m!=5)assert(zero==0);
       p+=zero==0;rows++;
    }
    cout<<rows<<" "<<p<<" "<<ties<<"\n";
}

// Enumerate every exceptional axis, all six face sign pairs and every signed
// omission count. Feasibility is a direct augmenting walk on a 16-by-16
// integer transportation matrix; there is no C4/regular-tournament oracle.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using AxisPair=pair<int,int>;
using Mat=array<array<int,16>,16>;
array<int,16> deg,inc;
array<long long,8> before{},after{},direct_cut{};
array<vector<int>,8> choices;
Mat cap,base;
vector<AxisPair> supports;
vector<int> codes;
int extra;
bool transport(){
    int f[16][16]={},supply[16],demand[16];
    for(int i=0;i<16;i++){supply[i]=demand[i]=deg[i];}
    for(int i=0;i<16;i++){
        int z=0;for(int j=0;j<16;j++)z+=min(cap[i][j],deg[j]);
        if(deg[i]>z){direct_cut[extra]++;return false;}
    }
    for(int i=0;i<16;i++)for(int j=0;j<16;j++){
        int x=min({cap[i][j],supply[i],demand[j]});
        f[i][j]=x;supply[i]-=x;demand[j]-=x;
    }
    while(true){
        int chain[32],todo[32],tail=0;fill(begin(chain),end(chain),-1);
        for(int i=0;i<16;i++)if(supply[i]){todo[tail++]=i;chain[i]=-2;}
        if(!tail)return true;
        int endcol=-1;
        for(int front=0;front<tail&&endcol<0;front++){
            int u=todo[front];
            if(u<16){
                for(int j=0;j<16;j++)if(cap[u][j]>f[u][j] && chain[16+j]==-1){
                    chain[16+j]=u;todo[tail++]=16+j;
                    if(demand[j]){endcol=j;break;}
                }
            }else{
                for(int i=0;i<16;i++)if(f[i][u-16] && chain[i]==-1){chain[i]=u;todo[tail++]=i;}
            }
        }
        if(endcol<0)return false;
        --demand[endcol];int v=16+endcol;
        while(chain[v]!=-2){int u=chain[v];if(u<16)++f[u][v-16];else --f[v][u-16];v=u;}
        --supply[v];
    }
}
void select_counts(int i){
    if(i==8){
        before[extra]++;
        if(transport()){
            after[extra]++;
            cout<<"S "<<extra;for(int c:codes)cout<<' '<<c;for(int d:deg)cout<<' '<<d;cout<<'\n';
        }
        return;
    }
    int sum=(8*(i?85:88)-639-inc[2*i]-inc[2*i+1])/5;
    for(int m:choices[i]){deg[2*i]=m;deg[2*i+1]=sum-m;select_counts(i+1);}
}
void try_signs(){
    for(int code=0;code<(1<<12);code++){
        cap=base;inc.fill(0);codes.clear();
        for(int k=0;k<6;k++){
            auto [i,j]=supports[k];int b=(code>>(2*k))&3;
            int u=2*i+(b>>1),v=2*j+(b&1);
            codes.push_back(4*(8*i+j)+b);
            inc[u]++;inc[v]++;cap[u][v]+=2;cap[v][u]+=2;
        }
        bool possible=true;
        for(int i=0;i<8;i++){
            choices[i].clear();int z=8*(i?85:88)-639-inc[2*i]-inc[2*i+1];
            if(z<0||z%5){possible=false;break;}
            int sum=z/5;
            for(int m=0;m<=sum;m++){
                int a=2403-inc[2*i]-5*m,b=2422-inc[2*i+1]-5*(sum-m);
                if(a>=0 && b>=0 && a%8==0 && b%8==0)choices[i].push_back(m);
            }
            if(choices[i].empty()){possible=false;break;}
        }
        if(possible)select_counts(0);
    }
}
int main(){
    for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)
        for(int s=0;s<2;s++)for(int t=0;t<2;t++){
            int num=0;for(int x:{0,15,240})num+=((x>>i&1)==s && (x>>j&1)==t);
            base[2*i+s][2*j+t]=base[2*j+t][2*i+s]=num%2;
        }
    // The unsigned loss vector is a loopless multigraph on eight axes.
    // Its vertex degrees are the seven minima plus five at "extra".
    for(extra=0;extra<8;extra++){
        if(extra==0){
            for(int u=1;u<8;u++)for(int v=u+1;v<8;v++){
                supports={{u,v}};
                for(int j=1;j<8;j++)if(j!=u&&j!=v)supports.emplace_back(0,j);
                sort(supports.begin(),supports.end());try_signs();
            }
        }else{
            supports.clear();
            for(int j=1;j<8;j++)if(j!=extra)supports.emplace_back(min(j,extra),max(j,extra));
            sort(supports.begin(),supports.end());try_signs();
        }
        cout<<"R "<<extra<<' '<<before[extra]<<' '<<after[extra]<<' '<<direct_cut[extra]<<'\n';
    }
}

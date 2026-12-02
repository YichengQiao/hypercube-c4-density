#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Graph=array<unsigned char,1024>;
array<array<int,4>,1792> sq;
array<array<int,7>,1024> inc;
array<array<int,128>,8> col;
array<int,1024> axis;
void geometry() {
    int id[256][8]{}, next=0, pos[8]{}, n=0, ni[1024]{};
    for(int v=0;v<256;v++)for(int j=0;j<8;j++)if(!(v&(1<<j))){
        id[v][j]=next;axis[next]=j;col[j][pos[j]++]=next++;
    }
    for(int v=0;v<256;v++)for(int j=0;j<8;j++)if(!(v&(1<<j)))
        for(int k=0;k<j;k++)if(!(v&(1<<k))){
            sq[n]={id[v][j],id[v][k],id[v^(1<<k)][j],id[v^(1<<j)][k]};
            for(int e:sq[n])inc[e][ni[e]++]=n;
            n++;
        }
}
struct State {
    Graph g; int oc[1792]{}, hist[5]{}, fpos[1792]{};
    vector<int> full;
    explicit State(Graph h):g(h) {
        for(int q=0;q<1792;q++){for(int e:sq[q])oc[q]+=g[e];hist[oc[q]]++;
            if(oc[q]==4){fpos[q]=int(full.size());full.push_back(q);}}
    }
    void flip(int e){
        int s=g[e]?-1:1;g[e]^=1;
        for(int q:inc[e]){
            int v=oc[q];
            if(v==4){int last=full.back();full[fpos[q]]=last;fpos[last]=fpos[q];full.pop_back();}
            hist[v]--;oc[q]+=s;hist[oc[q]]++;
            if(oc[q]==4){fpos[q]=int(full.size());full.push_back(q);}
        }
    }
    int even()const{return hist[0]+hist[2]+hist[4];}
    int price(int z,int d,int f,int ztar,int dtar,int zw,int dw)const{
        return 100*f+zw*max(0,ztar-z)+dw*max(0,dtar-d);
    }
    int eval(int add,int ztar,int dtar,int zw,int dw)const{
        int z=hist[0],d=even(),f=hist[4];
        for(int q:inc[add]){int v=oc[q];z-=v==0;d+=(v&1)?1:-1;f+=v==3;}
        return price(z,d,f,ztar,dtar,zw,dw);
    }
};
int main(int argc,char**argv){
    geometry();
    unsigned seed=stoul(argv[1]);int rounds=stoi(argv[2]),steps=stoi(argv[3]);
    mt19937 gen(seed);auto rnd=[&](unsigned k){return gen()%k;};
    Graph g{};for(auto& b:g){int v; if(!(cin>>v))return 2;b=v;}
    int upper[13];fill(upper,upper+13,9999);Graph champion=g,ranked=g;
    int record=100000;
    double expTab[5][2001];double temps[5]={13,23,38,50,74};
    for(int t=0;t<5;t++)for(int k=0;k<=2000;k++)expTab[t][k]=exp(-k/temps[t])*4294967296.;
    for(int r=0;r<rounds;r++){
        State s(r%9==0?g:(r%3==0?ranked:champion));
        int best=100000,ztar=9+r%4,dtar=53+2*(r%5),zw=45+rnd(111),dw=3+rnd(15);
        for(int step=0;step<steps;step++){
            int z=s.hist[0],d=s.even(),f=s.hist[4];
            if(f==0 || d>=53){
                bool save=false;
                for(int k=0;k<=min(12,z);k++)if(f<upper[k]){upper[k]=f;save=true;}
                if(save || f==0){
                    cout<<r<<' '<<step<<' '<<z<<' '<<d<<' '<<f<<' ';
                    for(auto b:s.g)cout<<int(b);cout<<'\n'<<flush;
                }
                if(!f)return 0;
            }
            int common=100*f+104*max(0,9-z)+10*max(0,53-d);
            if(common<record){record=common;ranked=s.g;}
            if(common<best && (r%4==0 || common<1300)){best=common;champion=s.g;}
            int old=s.price(z,d,f,ztar,dtar,zw,dw);
            int e=-1;
            if(z<ztar && s.hist[1] && rnd(100)<32){
                int q;do{q=rnd(1792);}while(s.oc[q]!=1);
                for(int b:sq[q])if(s.g[b])e=b;
            }else if(f && rnd(100)<72)e=sq[s.full[rnd(f)]][rnd(4)];
            else{do{e=rnd(1024);}while(!s.g[e]);}
            s.flip(e);
            int dest=-1,val=100000;
            int sample=4+rnd(10);
            for(int k=0;k<sample;k++){
                int b;do{b=col[axis[e]][rnd(128)];}while(s.g[b] || b==e);
                int cost=s.eval(b,ztar,dtar,zw,dw);
                if(cost<val){val=cost;dest=b;}
            }
            int heat=((step%2000)<180)?3+rnd(2):rnd(3);
            if(val<=old || gen()<expTab[heat][min(val-old,2000)])s.flip(dest);
            else s.flip(e);
        }
    }
}

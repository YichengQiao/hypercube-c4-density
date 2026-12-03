// All integral 0/1/2 horizontal multiplicities through a prescribed transported mass.
#include "../../phase64/layers/matching.hpp"
#include <cstdlib>
#include <string>
using T = array<int,7>;
array<int,448> role{},neg{},pos{},forbid{};
array<array<int,6>,448> faces{};
array<int,672> slack{};
vector<int> anchored[672];
vector<int> satFaces[448];
vector<int> oneFace,noFace;
array<array<int,4>,672> boundary{};
vector<int> chosenNeg,chosenPos;
Bank common{};
int radius, threshold=44;
long long nodes,cuts,boards,relax[7],front[7];

void both(int e){common[e>>6]^=U(1)<<(e&63);}
void changeNeg(int e,int step){
    if(role[e]==2 && (step==1 ? neg[e]==0 : neg[e]==1))both(e);
    neg[e]+=step;
    for(int q:faces[e])slack[q]+=step;
}
void positive(int at,const vector<int>& options,int heavy,T& quota,int rem){
    if(!rem){
        ++relax[heavy];
        if(matching(common,common,threshold)>=threshold)return;
        ++front[heavy];
        cout<<"W "<<radius<<' '<<heavy;
        for(int e:chosenNeg)cout<<' '<<e;cout<<" /";
        for(int e:chosenPos)cout<<' '<<e;cout<<'\n';
        return;
    }
    for(int j=at;j<(int)options.size();j++){
        int e=options[j],d=e>>6;
        if(!quota[d]||role[e]+pos[e]==2)continue;
        bool ok=true;for(int q:faces[e])if(!slack[q]){ok=false;break;}if(!ok)continue;
        ++pos[e];--quota[d];for(int q:faces[e])--slack[q];
        if(role[e]+pos[e]==2)both(e);
        chosenPos.push_back(e);positive(j,options,heavy,quota,rem-1);chosenPos.pop_back();
        if(role[e]+pos[e]==2)both(e);
        --pos[e];++quota[d];for(int q:faces[e])++slack[q];
    }
}
void fillPositive(){
    ++boards;
    // Each eligible slot is anchored on one saturated source square.
    // If that square gets no deletion, no promotion can use this slot.
    vector<int> options;
    T lost{},capacity{};int visited[48],nv=0;
    for(int v:noFace)if(!neg[v]){
        options.push_back(v);capacity[v>>6]+=2-role[v];
    }
    for(int e:chosenNeg){++lost[e>>6];
        for(int q:faces[e]){
            if(anchored[q].empty()||find(visited,visited+nv,q)!=visited+nv)continue;
            visited[nv++]=q;
            for(int v:anchored[q])if(!neg[v]){
                bool ok=true;for(int z:faces[v])if(!slack[z]){ok=false;break;}
                if(ok){options.push_back(v);capacity[v>>6]+=2-role[v];}
            }
        }
    }
    for(int heavy=0;heavy<7;heavy++){
        T quota=lost;quota[1]-=3;quota[heavy]+=3;
        bool ok=true;for(int d=0;d<7;d++)if(quota[d]<0||quota[d]>capacity[d])ok=false;
        if(ok)positive(0,options,heavy,quota,radius);
    }
}
void complete(int rem,int first){
    if(!rem){fillPositive();return;}
    if(rem==1 && radius>=4){
        // Two distinct squares through a promotable edge share only that
        // edge. A single final decrease elsewhere cannot open both.
        // A newly available promotion must currently have just one
        // unhit original saturated square, containing the final decrease.
        Bank seen{},wanted{};int loose=0;
        auto inspect=[&](int v){
            U bit=U(1)<<(v&63);if(seen[v>>6]&bit)return;seen[v>>6]|=bit;
            if(neg[v]||role[v]==2)return;
            int missing=-1;for(int q:satFaces[v])if(!slack[q]){
                if(missing!=-1)return;missing=q;
            }
            if(missing==-1){loose+=2-role[v];return;}
            for(int u:boundary[missing])if(u!=v)wanted[u>>6]|=U(1)<<(u&63);
        };
        for(int v:noFace)inspect(v);
        for(int v:oneFace)inspect(v);
        for(int e:chosenNeg)for(int q:satFaces[e])for(int v:boundary[q])inspect(v);
        if(loose<radius){
            for(int d=first>>6;d<7;d++)for(U x=wanted[d];x;x&=x-1){
                int e=64*d+countr_zero(x);if(e<first||neg[e]>=role[e]||forbid[e])continue;
                changeNeg(e,1);chosenNeg.push_back(e);fillPositive();chosenNeg.pop_back();changeNeg(e,-1);
            }
            return;
        }
    }
    for(int e=first;e<448;e++)if(neg[e]<role[e]&&!forbid[e]){
        changeNeg(e,1);chosenNeg.push_back(e);complete(rem-1,e);chosenNeg.pop_back();changeNeg(e,-1);
    }
}
void cut(int rem){
    ++nodes;Bank witness;
    if(matching(common,common,threshold,&witness)<threshold){++cuts;complete(rem,0);return;}
    if(!rem)return;
    vector<int> tried;
    for(int d=0;d<7;d++)for(U w=witness[d];w;w&=w-1){
        int e=64*d+countr_zero(w);if(forbid[e])continue;
        chosenNeg.push_back(e);changeNeg(e,1);cut(rem-1);changeNeg(e,-1);chosenNeg.pop_back();
        forbid[e]=1;tried.push_back(e);
    }
    for(int e:tried)forbid[e]=0;
}
int main(int argc,char**argv){
    int until=argc>1?atoi(argv[1]):3;if(until<0||until>8)return 2;
    if(argc>2)threshold=atoi(argv[2]);if(threshold<1||threshold>65)return 2;
    T counts{};array<int,448> fill{},anchor;anchor.fill(-1);
    for(int e=0;e<448;e++){cin>>role[e];counts[e>>6]+=role[e];if(role[e]==2)both(e);}
    for(int d=0;d<7;d++)assert(counts[d]==85+3*(d==1));
    int nq;cin>>nq;assert(nq==672);
    for(int q=0;q<672;q++){
        array<int,4> es;int total=0;for(int &e:es){cin>>e;total+=role[e];faces[e][fill[e]++]=q;}
        boundary[q]=es;slack[q]=6-total;assert(slack[q]>=0);
        if(slack[q]==0)for(int e:es){
            satFaces[e].push_back(q);if(role[e]<2 && anchor[e]<0)anchor[e]=q;
        }
    }
    for(int e=0;e<448;e++){assert(fill[e]==6);if(role[e]<2){
        if(anchor[e]>=0)anchored[anchor[e]].push_back(e);else noFace.push_back(e);
        if(satFaces[e].size()==1)oneFace.push_back(e);
    }}
    for(radius=0;radius<=until;radius++){
        nodes=cuts=boards=0;fill_n(relax,7,0);fill_n(front,7,0);cut(radius);
        cout<<"R "<<radius<<' '<<nodes<<' '<<cuts<<' '<<boards;
        for(int h=0;h<7;h++)cout<<' '<<relax[h]<<' '<<front[h];cout<<'\n'<<flush;
    }
}

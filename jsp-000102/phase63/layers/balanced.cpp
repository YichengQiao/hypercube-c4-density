// Reverse an alternating cycle with one edge of each participating direction on each parity.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <vector>
using namespace std;
using Graph=array<uint8_t,1024>;
struct Cycle{array<short,8> edge{};array<unsigned char,8> vertex{},toggle{};int n;};
struct Face{vector<int> ed;int dim,limit;};
vector<Cycle> cycles;vector<Face> faces;array<vector<int>,1024> onface,via;
int ids[256][8],cap[]={0,0,3,9,24,56,132,304},stslot[256][28],stmask[28],edgeA[1024],edgeX[1024],cols[8][128];
int pc(int x){return popcount(unsigned(x));}
int star(int d){return 4*d*(d-1)*(d-2)/6+2*(d==6)-5*(d<=2);}
void setup(){
    int t=0,per[8]{};for(int x=0;x<256;x++)for(int i=0;i<8;i++)if(!(x&(1<<i))){ids[x][i]=t;cols[i][per[i]++]=t;edgeA[t]=i;edgeX[t++]=x;}
    int k=0,slot=0;
    for(int dim=2;dim<=7;dim++)for(int m=1;m<256;m++)if(pc(m)==8-dim){
        if(dim==6)stmask[k]=m;
        for(int base=0;base<256;base++)if(!(base&~m)){
            Face f;f.dim=dim;f.limit=cap[dim];
            for(int x=0;x<256;x++)if((x&m)==base){
                if(dim==6)stslot[x][k]=slot+pc(x)%2;
                for(int d=0;d<8;d++)if(!((x|m)&(1<<d))){
                    int e=ids[x][d];f.ed.push_back(e);onface[e].push_back(faces.size());
                }
            }
            faces.push_back(f);if(dim==6)slot+=2;
        }
        if(dim==6)k++;
    }
    for(int t=3;t<=4;t++){
        vector<int>a(t),b(t);for(int i=0;i<t;i++)a[i]=b[i]=i;
        set<vector<int>>seen;vector<vector<int>> templates;
        do{do{
            for(int root=0;root<(1<<t);root++){
                vector<int> verts{root}, es;int x=root;bool simple=true;
                for(int j=0;j<2*t;j++){
                    int d=(j%2?b:a)[j/2];int y=x^(1<<d);es.push_back(min(x,y)*4+d);x=y;
                    if(j==2*t-1)break;
                    if(find(verts.begin(),verts.end(),x)!=verts.end()){simple=false;break;}verts.push_back(x);
                }
                if(!simple)continue;sort(es.begin(),es.end());
                if(seen.insert(es).second)templates.push_back(verts);
            }
        }while(next_permutation(b.begin(),b.end()));}while(next_permutation(a.begin(),a.end()));
        for(int m=0;m<256;m++)if(pc(m)==t){
            vector<int>d;for(int j=0;j<8;j++)if(m&(1<<j))d.push_back(j);
            int embed[16]{};for(int x=0;x<(1<<t);x++)for(int j=0;j<t;j++)if(x>>j&1)embed[x]|=1<<d[j];
            for(int base=0;base<256;base++)if(!(base&m))for(auto &pat:templates){
                Cycle c;c.n=2*t;
                for(int j=0;j<2*t;j++)c.vertex.at(j)=base|embed[pat[j]];
                for(int j=0;j<c.n;j++){int x=c.vertex[j],y=c.vertex[(j+1)%c.n],z=c.vertex[(j+c.n-1)%c.n];
                    int e=ids[min(x,y)][countr_zero(unsigned(x^y))];c.edge[j]=e;
                    c.toggle[j]=(x^y)|(x^z);via[e].push_back(cycles.size());
                }cycles.push_back(c);
            }
        }
        cerr<<"dimension "<<t<<" templates "<<templates.size()<<" cumulative "<<cycles.size()<<"\n";
    }
}
struct State{
    Graph g;vector<int> occ;int deg[256]{},sh[224]{},h[5]{},ex=0,sx=0,ns=0;
    explicit State(Graph a):g(a),occ(faces.size()){
        for(int e=0;e<1024;e++)if(g[e]){int x=edgeX[e],d=1<<edgeA[e];deg[x]|=d;deg[x^d]|=d;}
        for(int k=0;k<28;k++)for(int x=0;x<256;x++)sh[stslot[x][k]]+=star(pc(deg[x]&~stmask[k]));
        for(int q:sh){sx+=max(q-632,0);ns+=q>632;}
        for(int q=0;q<int(faces.size());q++){for(int e:faces[q].ed)occ[q]+=g[e];
            if(faces[q].dim==2)h[occ[q]]++;else ex+=max(0,occ[q]-faces[q].limit);}
    }
    int even()const{return h[0]+h[2]+h[4];}
    bool legal(const Cycle&c)const{for(int j=1;j<c.n;j++)if(g[c.edge[j]]==g[c.edge[j-1]])return false;return true;}
    void edge(int e){
        int x=edgeX[e],d=1<<edgeA[e],delta=g[e]?-1:1;
        for(int v:{x,x^d}){
            int old=deg[v],next=old^d;deg[v]=next;
            for(int k=0;k<28;k++)if(!(d&stmask[k])){
                int z=stslot[v][k],a=sh[z];
                sh[z]+=star(pc(next&~stmask[k]))-star(pc(old&~stmask[k]));
                sx+=max(0,sh[z]-632)-max(0,a-632);ns+=(sh[z]>632)-(a>632);
            }
        }
        g[e]^=1;
        for(int q:onface[e]){int old=occ[q],next=old+delta;occ[q]=next;
            if(faces[q].dim==2){h[old]--;h[next]++;}
            else{int lim=faces[q].limit;ex+=(next>lim&&delta==1)-(old>lim&&delta==-1);}
        }
    }
    void apply(const Cycle&c){
        for(int j=0;j<c.n;j++){
            int x=c.vertex[j],a=deg[x],b=a^c.toggle[j];deg[x]=b;
            for(int k=0;k<28;k++)if(pc(c.toggle[j]&stmask[k])==1){
                int z=stslot[x][k],old=sh[z],delta=star(pc(b&~stmask[k]))-star(pc(a&~stmask[k]));
                sh[z]+=delta;sx+=max(0,sh[z]-632)-max(0,old-632);ns+=(sh[z]>632)-(old>632);
            }
            int e=c.edge[j],delta=g[e]?-1:1;g[e]^=1;
            for(int q:onface[e]){int old=occ[q],next=old+delta;occ[q]=next;
                if(faces[q].dim==2){h[old]--;h[next]++;}
                else{int lim=faces[q].limit;ex+=(next>lim&&delta==1)-(old>lim&&delta==-1);}
            }
        }
    }
};
int main(int argc,char**argv){
    setup();int rounds=stoi(argv[1]),steps=stoi(argv[2]);mt19937 rand(stoul(argv[3]));Graph g{};
    for(auto&b:g){int z;if(!(cin>>z))return 1;b=z;}
    Graph elite=g,strict=g;int global=100000,minfull=999,near=999,localNear=10000000;long long attempts=0,accepted=0;
    bool steep=argc>4;
    for(int r=0;r<rounds;r++){
        State s(r%5==0?g:r%3==0&&minfull<999?strict:elite);
        int ss=8+rand()%20,hh=160+rand()%190,zz=185+rand()%190,vv=4+rand()%12,temperature=70+rand()%65;
        int ff=r%3?55:18;
        if(steep){ss=10+rand()%15;hh=450+rand()%330;zz=1800+rand()%500;vv=30+rand()%24;ff=r%2?12:28;}
        auto price=[&](){return ff*s.h[4]+ss*s.sx+hh*s.ex+zz*max(0,9-s.h[0])+vv*max(0,53-s.even());};
        int tabu[1024]{};int milestone=1000000;
        for(int step=0;step<steps;step++){
            bool eligible=s.h[0]>=9&&s.even()>=53&&s.ex==0;
            int q=(steep?14:40)*s.h[4]+12*s.sx+185*s.ex+200*max(0,9-s.h[0])+14*max(0,53-s.even());
            if(q<global){global=q;elite=s.g;}
            bool best=eligible&&s.sx==0&&s.h[4]<minfull;
            bool nbest=eligible&&s.h[4]<near;
            int merit=(s.ns*500+s.sx)*1000+s.h[4];
            bool starbest=eligible&&merit<localNear;
            if(starbest)localNear=merit;
            if(best){minfull=s.h[4];strict=s.g;}
            if(nbest)near=s.h[4];
            if(best||nbest||starbest||s.h[4]==0){
                cout<<r<<' '<<step<<' '<<s.h[0]<<' '<<s.even()<<' '<<s.h[4]<<' '<<s.ex<<' '<<s.ns<<' '<<s.sx<<' ';
                for(auto b:s.g)cout<<int(b);cout<<'\n'<<flush;
                if(!s.h[4])return 0;
            }
            if(steep){
                // Enumerate every degree-histogram preserving one-for-one column exchange.
                // Touch the removed edge once, then try every possible inserted edge with the required types.
                int bestScore=1000000,count=0,br=-1,ba=-1;
                for(int i=0;i<8;i++)for(int rm:cols[i]){
                    if(!s.g[rm])continue;int x=edgeX[rm],d=1<<i,lo=pc(s.deg[x])-1,hi=pc(s.deg[x^d])-1;
                    if(lo>hi)swap(lo,hi);
                    s.edge(rm);
                    for(int ad:cols[i])if(ad!=rm&&!s.g[ad]){
                        int y=edgeX[ad],l=pc(s.deg[y]),h=pc(s.deg[y^d]);if(l>h)swap(l,h);
                        if((l!=lo||h!=hi)&&((rand()%100)>7||l>=7||h>=7))continue;
                        s.edge(ad);int pr=price();s.edge(ad);attempts++;
                        if((tabu[rm]>step||tabu[ad]>step)&&pr>=milestone)continue;
                        if(pr<bestScore){bestScore=pr;br=rm;ba=ad;count=1;}
                        else if(pr==bestScore&&rand()%(++count)==0){br=rm;ba=ad;}
                    }
                    s.edge(rm);
                }
                if(br<0)break;s.edge(br);s.edge(ba);accepted++;milestone=min(milestone,bestScore);
                tabu[br]=tabu[ba]=step+3+rand()%9;continue;
            }
            int anchor=-1;
            if(rand()%100<72){int target=(s.h[0]<9&&s.h[1]&&rand()%100<54)?1:4;
                int f=rand()%1792;
                for(int n=0;n<1792;n++,f=(f+1)%1792)if(s.occ[f]==target){
                    int j=rand()%4;
                    while(!s.g[faces[f].ed[j]])j=(j+1)%4;
                    anchor=faces[f].ed[j];break;
                }
            }
            int old=price();int heat=temperature+(step%1900<90?110:0);
            bool exchange=rand()%100<91;
            if(exchange){
                int rm=-1,add=-1;
                for(int z=0;z<100&&add<0;z++){
                    rm=anchor>=0&&z<3?anchor:rand()%1024;
                    if(!s.g[rm])continue;
                    int x=edgeX[rm],d=1<<edgeA[rm];
                    int dl=pc(s.deg[x])-1,dh=pc(s.deg[x^d])-1;
                    for(int w=0;w<12;w++){
                        int e=cols[edgeA[rm]][rand()%128],y=edgeX[e];
                        if(s.g[e])continue;
                        int p=pc(s.deg[y]),q=pc(s.deg[y^d]);
                        if((dl==p&&dh==q)||(dl==q&&dh==p)){add=e;break;}
                    }
                }
                if(add<0)continue;
                attempts++;s.edge(rm);s.edge(add);
                int inc=price()-old;
                if(inc<=0 || double(rand())/4294967296.0<exp(-double(inc)/heat))accepted++;
                else{s.edge(add);s.edge(rm);}
                continue;
            }
            const Cycle* c=nullptr;
            for(int k=0;k<170;k++){
                int i=anchor<0||k>=115?rand()%cycles.size():via[anchor][rand()%via[anchor].size()];
                if(s.legal(cycles[i])){c=&cycles[i];break;}
            }
            if(!c)continue;
            attempts++;s.apply(*c);int inc=price()-old;
            if(inc<=0 || double(rand())/4294967296.0<exp(-double(inc)/heat))accepted++;else s.apply(*c);
        }
    }
    cerr<<"proposed "<<attempts<<" accepted "<<accepted<<" best "<<minfull<<" near "<<near<<" energy "<<global<<"\n";
    return 0;
}

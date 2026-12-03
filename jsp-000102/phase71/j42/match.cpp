#define main extend_main
#include "../../phase70/deg/extend.cpp"
#undef main

using Col=array<uint64_t,5>;
Col pack(G a,G b){
    Col g{};
    for(int d=0;d<5;d++)for(int i=0;i<16;i++){
        int x=add(i,d);
        if(a[d]>>i&1)g[d]|=uint64_t(1)<<x;
        if(b[d]>>i&1)g[d]|=uint64_t(1)<<(32+x);
    }
    return g;
}

int greedy(const Col &a,const Col&b,int start,int inc){
    uint64_t free=~0ull;
    int d=start;
    for(int i=0;i<5;++i){
        int jump=1<<d;
        uint64_t keep=a[d]&b[d]&free&(free>>jump);
        free^=keep^(keep<<jump);
        d=(d+inc)%5;
    }
    return 32-popcount(free)/2;
}

struct Candidate {
    int id,cap;
    G bottom,top;
    Col mask;
};

int main(){
    int nleft,nright;
    cin>>nleft>>nright;
    map<S,vector<Candidate>> bank;
    for(int i=0;i<nleft;i++){
        S q;G x,y;
        for(auto &d:q)cin>>d;
        for(auto &d:x)cin>>d;
        for(auto &d:y)cin>>d;
        int cap=n(x)+n(y)-86;
        assert(cap>=18&&cap<=22);
        bank[q].push_back({i,cap,x,y,pack(x,y)});
    }
    S p={0,1,2,3,4};
    do{for(int t=0;t<32;t++)maps.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()));
    long long visited=0,exact=0,survive=0;
    for(int j=0;j<nright;j++){
        array<G,4> sheets;
        for(auto &g:sheets)for(auto &w:g)cin>>w;
        S q{};
        for(int d=0;d<5;d++){
            q[d]=85;
            for(auto g:sheets)q[d]-=N(g[d]);
        }
        for(int k=0;k<3840;k++){
            auto &move=maps[k];
            S target;
            for(int d=0;d<5;d++)target[move.p[d]]=q[d];
            auto list=bank.find(target);
            if(list==bank.end())continue;
            G a=move(sheets[0]),b=move(sheets[1]);
            for(int f=0;f<2;f++){
                if(f)swap(a,b);
                Col bits=pack(a,b);
                for(auto &x:list->second){
                    visited++;
                    if(greedy(bits,x.mask,0,1)>x.cap)continue;
                    if(greedy(bits,x.mask,4,4)>x.cap)continue;
                    bool prune=false;
                    for(int h=1;h<5;h++)
                        if(greedy(bits,x.mask,h,1)>x.cap||greedy(bits,x.mask,4-h,4)>x.cap){
                            prune=true;break;
                        }
                    if(prune)continue;
                    exact++;
                    int v=matching(a,x.bottom,~0u)+matching(b,x.top,~0u);
                    if(v>x.cap)continue;
                    cout<<x.id<<" "<<j<<" "<<k<<" "<<f<<" "<<v<<"\n";
                    survive++;
                }
            }
        }
    }
    cerr<<visited<<" "<<exact<<" "<<survive<<"\n";
}

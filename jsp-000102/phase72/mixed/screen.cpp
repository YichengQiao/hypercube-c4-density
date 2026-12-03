#define HELPER_ONLY
#include "../highnew/match.cpp"
#include "../highnew/joint.h"
#include "../highnew/forced.hpp"
using V=array<int,6>;
using Bank=map<V,vector<G>>;
using Map=map<V,int>;
using Keep=map<V,set<G>>;
V size6(G g){V s;for(int i=0;i<6;i++)s[i]=popcount(g[i]);return s;}
V sub(V a,V b){for(int i=0;i<6;i++)a[i]-=b[i];return a;}
V sort6(V a){sort(a.begin(),a.end());return a;}
Bank readBank(int size){
    Bank b;int n;cin>>n;
    for(int i=0;i<n;i++){
        G v;for(auto&u:v)cin>>u;
        V s=size6(v);assert(accumulate(s.begin(),s.end(),0)==size);
        b[s].push_back(pack(v));
    }
    return b;
}
struct Move{
    V p; int im[64],t;
    Move(V perm,int shift):p(perm),t(shift){
        im[0]=shift;
        for(int x=1;x<64;x++)im[x]=im[x&(x-1)]^(1<<p[countr_zero((unsigned)x)]);
    }
    int to(int x,int d)const{
        return (im[x]^( (popcount((unsigned)t)%2) << p[d]))>>1;
    }
    G push(G q)const{
        G g={};
        for(int i=0;i<6;++i)for(U m=q[i];m;m&=m-1)
            g[p[i]]|=1u<<to(a[i][countr_zero(m)],i);
        return g;
    }
    G pull(G q)const{
        G g={};
        for(int i=0;i<6;++i)for(int x:a[i])if(q[p[i]]>>to(x,i)&1)g[i]|=1u<<(x>>1);
        return g;
    }
};
struct Job{const vector<G>* group;int* best; int cap; set<G>*dst;};
long scan(G near, const Bank&b,const V&req, const set<V>& valid, Map&best, const Map&other,Keep& keep,bool collect){
    long count=0;
    V p={0,1,2,3,4,5};
    do{
        vector<Job>jobs;
        for(auto &[q,list]:b){
            V s;for(int i=0;i<6;i++)s[i]=q[p[i]];
            V f=sub(req,s);
            if(!valid.count(sort6(f)))continue;
            if(collect&&!other.count(f))continue;
            int cap=collect?43-other.at(f):31;
            if(cap<0)continue;
            auto [r,_]=best.try_emplace(s,32);
            jobs.push_back({&list,&r->second,cap,collect?&keep[s]:nullptr});
        }
        if(jobs.empty())continue;
        for(int t=0;t<64;t++){
            Move move(p,t);G g=move.push(near);
            for(auto &job:jobs) for(auto &f:*job.group){
                count++;
                int lim=collect?job.cap:*job.best-1;
                int m=matching(g,f,lim);
                if(m<=lim){
                    *job.best=min(*job.best,m);
                    if(collect)job.dst->insert(move.pull(f));
                }
            }
        }
    }while(next_permutation(p.begin(),p.end()));
    return count;
}
#ifdef GPU
#include "driver.hpp"
#endif
int main(){
#ifdef GPU
    Parallel parallel;
#endif
    for(int i=0;i<6;i++){
        int k=0;for(int x=0;x<64;x++)if(!(x>>i&1))a[i][k++]=(popcount((U)x)%2)?x^(1<<i):x;
    }
    Bank f[2]={readBank(132),readBank(130)};
    set<V> allowed[2];for(int j=0;j<2;j++)for(auto &[v,_]:f[j])allowed[j].insert(sort6(v));
    int id;
    while(cin>>id){
        W holes,H=0;cin>>holes;
        for(int x=0;x<64;x++)if(!(holes>>x&1))H|=1ull<<((x>>1)+32*(popcount((U)x)%2));
        G q[2];for(auto&v:q)for(auto&u:v)cin>>u;
        V req=sub(sub({85,85,85,85,85,85},size6(q[0])),size6(q[1]));
        Map best[2];Keep dst[2];
        long a=scan(q[0],f[0],req,allowed[1],best[0],best[1],dst[0],false);
#ifdef GPU
        long b=parallel.run(q[1],f[1],req,best[1],best[0],dst[1]);
#else
        long b=scan(q[1],f[1],req,allowed[0],best[1],best[0],dst[1],true);
#endif
        for(auto i=best[1].begin();i!=best[1].end();){
            if(dst[1][i->first].empty())i=best[1].erase(i);else i++;
        }
        long c=scan(q[0],f[0],req,allowed[1],best[0],best[1],dst[0],true);
        long tested=0,possible=0,room=0,open=0;nodes=0;
        for(auto &[s,grp]:dst[0]){
            vector<Node> large;for(auto&z:grp)large.emplace_back(z,pack(q[0]));
            for(auto y:dst[1].at(sub(req,s))){
                Node g(y,pack(q[1]));
                for(auto &f:large){
                    tested++;
                    if(f.initial.n+g.initial.n<85)continue;
                    possible++;
                    if(matching(f.graph,g.graph,28)>28)continue;
                    room++;
                    int k=evaluate(f,g,H,20000);
                    if(k==1){
                        cerr<<"WITNESS "<<id<<" "<<H<<endl;
                        for(auto word:{pack(q[0]),pack(q[1]),f.graph,g.graph}){
                            for(auto v:word)cerr<<v<<' ';cerr<<endl;
                        }return 1;
                    }
                    if(k)open++;
                }
            }
        }
        cout<<id<<" "<<best[0].size()<<" "<<best[1].size()<<" "<<a<<" "<<b<<" "<<c
            <<" "<<tested<<" "<<possible<<" "<<room<<" "<<nodes<<" "<<open<<endl;
    }
}

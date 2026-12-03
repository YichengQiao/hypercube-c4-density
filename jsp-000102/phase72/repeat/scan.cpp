#include "engine.hpp"
#include "launch.h"
struct Work{const vector<G>*bank;int*best;set<G>*dst;int lim;};
long cpu(const vector<Move>&frames,G q,const Bank&b,const set<V>&ok,Map&best,Map&other,Keep&dst,V req,bool save){
    long tests=0;
    for(int j=0;j<46080;j+=64){
        vector<Work> jobs;
        for(auto &[sp,vals]:b){
            V pick;for(int i=0;i<6;i++)pick[i]=sp[frames[j].p[i]];
            V complement=sub(req,pick);
            if(save){
                auto it=other.find(complement);
                if(it!=other.end())jobs.push_back({&vals,nullptr,&dst[pick],overall-it->second});
            }else if(ok.count(ordered(complement))){
                int* ptr=&best.try_emplace(pick,32).first->second;
                jobs.push_back({&vals,ptr,nullptr,0});
            }
        }
        if(jobs.empty())continue;
        for(int t=j;t<j+64;t++){
            G near=frames[t].push(q);
            for(auto c:jobs){
               tests+=c.bank->size();
               if(save){ for(auto f:*c.bank)if(matching(near,f,c.lim)<=c.lim)c.dst->insert(frames[t].pull(f));}
               else for(auto f:*c.bank)*c.best=min(*c.best,matching(near,f,*c.best-1));
            }
        }
    }
    return tests;
}
int main(int argc,char**argv){
    string mode=argv[1];int parent=(mode=="two"?2:(mode=="parent"||mode=="one"));
    overall=43+parent;Parallel dev;Bank b[2];set<V>ok;
    for(int j:{0,1}){
        int n;cin>>n;while(n--){
           G f;for(auto &x:f)cin>>x;
           V k=spectrum(f);b[j][k].push_back(base.push(f));if(j)ok.insert(ordered(k));
        }
    }
    int id;while(cin>>id){
        W holes,H=0;cin>>holes;
        for(U x=0;x<64;x++)if(!(holes>>x&1))H|=1ull<<((popcount(x)%2==0?32:0)+(x&31));
        G q[2];for(auto &s:q)for(auto &f:s)cin>>f;
        V req=sub(sub({85,85,85,85,85,85},spectrum(q[0])),spectrum(q[1]));if(parent==1)++req[id%6];
        if(parent==2){
          int k=id%21;
          for(int i=0;i<6;i++)for(int j=i;j<6;j++)if(k--==0)req[i]++,req[j]++;
        }
        Map best[2];Keep dst[2];
        long a=cpu(dev.moves,q[0],b[0],ok,best[0],best[1],dst[0],req,false);
        long b0=dev.run(q[1],b[1],req,best[1],best[0],dst[1]);
        long c=cpu(dev.moves,q[0],b[0],ok,best[0],best[1],dst[0],req,true);
        Checks obs;
        for(auto&[v,x]:dst[0]){
           vector<Sheet>bank;for(auto f:x)bank.emplace_back(f,base.push(q[0]));
           G layer=base.push(q[1]);
           for(auto g:dst[1].at(sub(req,v))){
               Sheet r(g,layer);for(auto&f:bank)obs.check(f,r,H);
           }
        }
        cout<<id<<" "<<best[0].size()<<" "<<best[1].size()<<" "<<a<<" "<<b0<<" "<<c<<" "
            <<obs.tests<<" "<<obs.fit<<" "<<obs.room<<" "<<obs.failed<<endl;
    }
}



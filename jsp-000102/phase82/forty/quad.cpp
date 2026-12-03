#define FULL
#include "one.cpp"
int main(int ac,char**av){
 setup();build();one();
 L tail{41,41,43,43};
 types[0]=tail;target_k=40;mode=0;files[0].open(av[1],ios::binary);assert(files[0]);
 int a=obs.size();obs.push_back({});gr.push_back({});
 vector<int>v;for(int j:where)if(nh[j]==4)v.push_back(j);
 for(int i=0;i<17;i++){
    if(ac>2&&i<atoi(av[2]))continue;
    int c=v[i];
    // List all B,D with enough far-link capacity, grouped by B.
    using Row=array<int,3>;
    map<int,vector<Row>> choices;
    for(int d:adj[root[c]][4][0]){
       int cd=rank_(c,d);
       for(int b0:adj[root[d]][4][2]){
          int b=mv(op[d],b0),bd=lim[root[d]][b0];
          L label;for(int k=0;k<4;k++)label[k]=9+cols[b][k]+cols[c][k]+cols[d][k];
          sort(label.begin(),label.end());
          if(label==tail) choices[b].push_back({d,bd,cd});
       }
    }
    long acCount=0,hist[6]={};
    for(int shift=0;shift<16;shift++){
        auto g=graph(ops[shift].apply(obs[c]));
        for(int p=0;p<int(all.size());p++){
            int acap=bound(g,all[p]);assert(acap<=21);hist[acap-16]++;
            if(acap<20)continue;
            acCount++;
            obs[a]=ops[shift].apply(patterns[p]);gr[a]=graph(obs[a]);
            for(auto &[b,rows]:choices){
                int ab=bound(gr[a],gr[b]);
                if(ab<18)continue;
                for(auto[d,bd,cd]:rows)if(bd+acap>=40 && ab+cd>=38)
                    leaf(a,b,c,d,0,ab,acap,bd,cd);
            }
        }
    }
    cout<<i; for(auto x:hist)cout<<" "<<x;
    cout<<" : "<<acCount<<" "<<choices.size()<<" "<<matchok[0]<<" "<<viable[0]<<" "<<post[0]<<endl;
 }
}

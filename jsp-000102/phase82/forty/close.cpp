#define JOIN
#include "paired.cpp"
int main(int ac,char**av){
 setup();build();roles(av[1]);
 types={{40,40,44,44},{40,41,43,44},{40,42,42,44},{40,42,43,43},
        {41,41,42,44},{41,41,43,43},{41,42,42,43},{42,42,42,42}};
 target_k=40;mode=-1;for(int k=0;k<8;k++){files[k].open(string(av[2])+to_string(k),ios::binary);assert(files[k]);}
 int expr=atoi(av[3]),h=expr/1000,p=expr/100%10,q=expr/10%10,r=expr%10;
 int step=ac>4?atoi(av[4]):1;
 int a=obs.size();gr.push_back({});obs.push_back({});
 // Build maximum table for the low-hole links.
 int mx[5][5]={};vector<int> ds;
 for(int u:where)for(int b=0;b<a;b++){
    int &m=mx[nh[u]][nh[b]];m=max(m,int(lim[root[u]][b]));
 }
 for(int b=0;b<a;b++)if(nh[b]==r)ds.push_back(b);
 vector<uint8_t> cap(a);long long pre=0,tested=0;int na=0;
 for(int i=0;i<high[h].size();i+=step){
    obs[a]=high[h][i];gr[a]=graph(obs[a]);auto A=spec(obs[a]);na++;
    vector<int>B,C;
    for(int t=0;t<a;t++)if(nh[t]==p||nh[t]==q){
        int n=cap[t]=bound(gr[a],gr[t]);assert(n<=23);
        if(nh[t]==p&&n+mx[q][r]>=38)B.push_back(t);
        if(nh[t]==q&&n+mx[p][r]>=40)C.push_back(t);
    }
    for(int b:B)for(int c:C){
        int needCD=38-cap[b],needBD=40-cap[c];
        assert(needBD>=17);pre++;
        auto &e=adj[root[b]][r][needBD-17];
        auto &w=needCD<=16?ds:adj[root[c]][r][needCD-17];
        visits+=min(e.size(),w.size());
        auto go=[&](int d,int bd,int cd){
           ++tested;L t;for(int j=0;j<4;j++)t[j]=A[j]+cols[b][j]+cols[c][j]+cols[d][j];
           sort(t.begin(),t.end());int k=find(types.begin(),types.end(),t)-types.begin();
           if(k>=8)return;
           leaf(a,b,c,d,k,cap[b],cap[c],bd,cd);
        };
        if(e.size()<=w.size()||needCD<=16){
           for(int u:e){int d=mv(op[b],u),x=rank_(c,d);if(x>=needCD)go(d,lim[root[b]][u],x);}
        }else for(int u:w){int d=mv(op[c],u),x=rank_(b,d);if(x>=needBD)go(d,x,lim[root[c]][u]);}
    }
 }
 cout<<na<<" "<<pre<<" "<<visits<<" "<<tested<<endl;
 for(int k=0;k<8;k++)cout<<k<<" "<<matchok[k]<<" "<<viable[k]<<" "<<post[k]<<endl;
}

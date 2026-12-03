int main(int ac,char**av){
 V p{0,1,2,3,4};do{for(int k=0;k<32;k++)ops.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()-1));
 auto get=[](int k){
    gap=k;seen.clear();small.clear();
    for(U h=1;h<65536;h++)if(popcount(h)>=2&&popcount(h)<=4)lessChart(h);
    map<V,vector<G>>blocks;
    for(auto&g:small){
       V q=spec(g),s=q;sort(s.begin(),s.begin()+4);
       for(int j=0;j<768;j+=32)if(spec(ops[j].apply(g))==s){
         blocks[s].push_back(ops[j].apply(g));break;
       }
    }
    return blocks;
 };
 auto a=get(atoi(av[1])),b=get(atoi(av[2]));
 using Key=array<pair<int,int>,5>;
 auto key=[](V x,V y){
     Key k;for(int d=0;d<5;d++)k[d]={x[d],y[d]};
     sort(k.begin(),k.end()-1);return k;};
 map<Key,int>caps,best;
 V q,r;while(cin>>q[0]){
    for(int i=1;i<5;i++)cin>>q[i];
    for(auto&v:r)cin>>v;int x;cin>>x;caps[key(q,r)]=x;
 }
 vector<Block>K(48);
 for(auto &[q,bank]:a){
    map<V,vector<Graph>>z;
    for(auto&[r,other]:b)for(auto g:other)z[r].push_back(graph(g));
    vector<tuple<int,Key,V>> work;
    for(int j=0;j<48;j++){
       V x=spec(ops[16*j].apply(bank.front()));
       for(auto&[r,N]:z){
          auto k=key(x,r);if(caps.count(k))work.emplace_back(j,k,r);
       }
    }
    for(G g:bank){
       for(int j=0;j<768;j++)K[j/16].g[j%16]=graph(ops[j].apply(g));
       for(auto&v:K)v.setup();
       for(auto &[j,k,r]:work){
           int &n=best[k],max=caps[k];if(n>=max)continue;
           for(Graph const&N:z.at(r)){
              n=K[j].go(N,n);if(n>=max){assert(n==max);break;}
           }
       }
    }
 }
 for(auto &[k,v]:best){for(auto t:k)cout<<t.first<<" ";for(auto t:k)cout<<t.second<<" ";cout<<v<<"\n";}
}

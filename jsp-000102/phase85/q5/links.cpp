// All placements of a tight chamber against one at specified deficiency.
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
 auto a=get(0),b=get(atoi(av[1]));
 long attempts=0;
 map<pair<V,V>,int>caps;
 V q,r;while(cin>>q[0]){
    for(int i=1;i<5;i++)cin>>q[i];
    for(auto&v:r)cin>>v;int x;cin>>x;caps[{q,r}]=x;
 }
 for(auto &[q,bank]:a){
    map<V,set<Graph>> images;
    for(auto&g:bank)for(auto&m:ops){G k=m.apply(g);images[spec(k)].insert(graph(k));}
    for(auto&[r,other]:b){
        vector<Graph>z;for(auto g:other)z.push_back(graph(g));
        map<array<pair<int,int>,4>,int>keys;
        for(auto&[s,w]:images){
          array<pair<int,int>,4>key;
          for(int i=0;i<4;i++)key[i]={s[i],r[i]};
          sort(key.begin(),key.end());
          int upper=caps.at({s,r});int &best=keys[key];if(best==upper)continue;
          vector<Graph>v(w.begin(),w.end());
          for(auto N:z){
            for(auto M:v){
                attempts++;U avail=65535;
                for(int k=0;k<16;k++){U v=M[k]&N[k]&avail;avail^=v&-v;}
                if(16+popcount(avail)<=best)continue;
                int n=bound(M,N);assert(n<=upper);best=max(best,n);
                if(best==upper)break;
            }if(best==upper)break;
          }
          for(int i:s)cout<<i<<" ";for(int i:r)cout<<i<<" ";cout<<best<<endl;
        }
    }
 }
 cerr<<attempts<<endl;
}

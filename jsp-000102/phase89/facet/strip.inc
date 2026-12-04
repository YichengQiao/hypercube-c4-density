int main(){
 V p{0,1,2,3,4};do{for(int k=0;k<32;k++)ops.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()-1));
 gr.resize(2);
 int nb;cin>>nb;vector<V>book(nb);map<V,int>idx;
 for(int j=0;j<nb;j++){for(int&v:book[j])cin>>v;idx[book[j]]=j;}
 auto price=[](Graph a,Graph b){gr[0]=a;gr[1]=b;return Link(0,1);};
 vector<vector<Graph>>banks(nb);
 for(gap=0;gap<=1;gap++){
    seen.clear();small.clear();
    for(int u=1;u<65536;u++)if(popcount((U)u)==2||popcount((U)u)==3)lessChart(u);
    for(G v:small)for(int k=0;k<768;k+=32){
       auto w=ops[k].apply(v);if(!idx.count(spec(w)))continue;
       auto&b=banks[idx[spec(w)]];
       Graph f[32];shift(graph(w),f);b.insert(b.end(),begin(f),end(f));
    }
 }
 for(auto&b:banks){sort(b.begin(),b.end());b.erase(unique(b.begin(),b.end()),b.end());assert(b.size());}
 int ID,n,target,limit;long tried=0,pairs=0,ok=0;
 while(cin>>ID>>n>>target>>limit){
   Graph far[2];for(auto &a:far){G g;for(auto&x:g)cin>>x;a=graph(g);}
   U r,link=0;cin>>r;for(int j=0;j<32;j++)if(r>>xx(j)&1)link|=1u<<j;
   long steps=0,probes=0,results=0;
   while(n--){
      int j[2],l[2];cin>>j[0]>>j[1]>>l[0]>>l[1];assert(cin);
      if(l[0]+l[1]>limit)continue;
      array<vector<Pl>,2>bank;
      for(int k=0;k<2;k++)for(auto &a:banks[j[k]]){
         int stop=limit-l[k^1];tried++;
         if(greedy(a,far[k],0)<32-stop)continue;
         int h=32-bound(a,far[k]);
         if(h>stop)continue;
         assert(h>=l[k]);
         bank[k].push_back({a,price(a,far[k]).match(0).force,short(h),0});
      }
      for(auto &a:bank[0])for(auto &b:bank[1]){
        int slack=limit-a.score-b.score;if(slack<0)continue;
        ++steps;
        U ban=slack?0:(link&a.force&b.force);
        if(greedy(a.g,b.g,ban)<target)continue;
        auto t=price(a.g,b.g).match(ban);
        if(t.cap<target)continue;
        ++probes;
        U force=t.cap==target?t.force:0;
        if(!slack&&force){
          if(price(a.g,far[0]).match(link&force&b.force).cap<32-a.score)continue;
          if(price(b.g,far[1]).match(link&force&a.force).cap<32-b.score)continue;
        }
        ++results;
        if(++ok>500000){cerr<<"overload "<<ID<<" "<<steps<<endl;return 2;}
        cout<<ID<<" "<<slack<<" "<<force;
        for(auto &u:{a.g,b.g})for(auto w:u)cout<<" "<<w;
        cout<<"\n";
      }
   }
   cerr<<ID<<" "<<steps<<" "<<probes<<" "<<results<<endl;
   pairs+=steps;
 }
 cerr<<tried<<" "<<pairs<<" "<<ok<<endl;
}

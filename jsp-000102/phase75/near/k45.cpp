int main(int argc,char**argv){
 assert(argc==2);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int k=atoi(argv[1]),n;map<Q,vector<Root>> lows;
 cin>>n;
 while(n--){
    G g;for(auto&v:g)cin>>v;
    assert(popcount(g[5])==32-k);
    lows[count(g)].emplace_back(0,g,graph(g));
 }
 vector<G> hi;cin>>n;while(n--){
    G g;for(auto&v:g)cin>>v;
    hi.push_back(g);
 }
 cin>>n;while(n--){Q q;for(auto&v:q)cin>>v;valid.insert(q);}
 long all=0,exp=0,parents=0,solutions=0,weak=0;
 for(auto g:hi){
    array<int,6>p{0,1,2,3,4,5};map<Q,set<G>>seen;
    do{
       if(popcount(g[find(p.begin(),p.end(),5)-p.begin()])!=19+k)continue;
       for(int t=0;t<64;t++){
          auto v=Move(p,t).apply(g);
          seen[count(v)].insert(v);
       }
    }while(next_permutation(p.begin(),p.end()));
    for(auto&[v,bank]:seen){
       vector<Root>rows;for(auto&z:bank)rows.emplace_back(0,z,graph(z));
       for(auto&[w,ls]:lows){
          Q q;for(int i=0;i<5;i++)q[i]=v[i]+w[i];sort(q.begin(),q.end());if(!valid.count(q))continue;
          for(int s=0;s<int(rows.size());s+=128)for(auto &a:ls)for(int j=s;j<min(s+128,int(rows.size()));j++){
             all++;auto&b=rows[j];
             if(greedy<5,0,1,2,3,4>(a,b)>26||greedy<4,3,2,1,0,5>(a,b)>26||
                greedy<2,3,0,5,4,1>(a,b)>26||greedy<1,0,4,2,5,3>(a,b)>26)continue;
             exp++;A x;for(int r=0;r<32;r++)x[r]=a.adj[r]&b.adj[r];
             Match m(x,26);if(m.n>26)continue;parents++;
             if(m.n!=26){weak++;print(cout,a.g,b.g,0);continue;}
             for(auto u:maximum(x,m)){solutions++;print(cout,a.g,b.g,u);}
          }
       }
    }
 }
 cerr<<k<<" "<<all<<" "<<exp<<" "<<parents<<" "<<solutions<<" "<<weak<<endl;
}

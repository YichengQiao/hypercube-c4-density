struct Seeds {
 vector<G>data;
 vector<vector<int>>stab;
 void get(int degree,const vector<Move>&actions){
    int n;cin>>n;
    while(n--){
       G s;for(auto&x:s)cin>>x;
       int vol;cin>>vol;
       array<int,6>p{0,1,2,3,4,5};int i=0;while(popcount(s[i])!=degree)i++;
       swap(p[i],p[5]);s=Move(p,0).apply(s);
       vector<int>aut;
       for(int j=0;j<(int)actions.size();j++){
           auto&p=actions[j].p;
           bool ok=true;for(int d=0;d<6;d++)if(popcount(s[d])!=popcount(s[p[d]]))ok=false;
           if(ok&&actions[j].apply(s)==s)aut.push_back(j);
       }
       assert(aut.size()*vol==46080 && aut[0]==0 && aut.size()<=2);
       data.push_back(s);stab.push_back(aut);
    }
 }
};
A graph(G v){
    A adj{};
    for(U j=0;j<32;j++){
       int x=j|((popcount(j)&1)<<5);
       for(int d=0;d<6;d++)if(v[d]>>slot(x,d)&1)adj[j]|=1u<<((x^(1<<d))&31);
    }
    return adj;
}
using Row=array<uint16_t,4>;
int main(int argc,char**argv){
 assert(argc==3);
 array<int,6>p{0,1,2,3,4,5};vector<Move>actions;
 do{for(int t=0;t<64;t++)actions.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 Seeds a,b;a.get(26,actions);b.get(25,actions);
 int first=atoi(argv[1]),last=atoi(argv[2]);assert(0<=first&&first<last&&last<=int(a.data.size()));
 vector<A>hf;for(auto g:b.data)hf.push_back(graph(g));
 map<Q,array<long,3>>stats;long tests=0,raw=0,rows=0;
 for(int i=first;i<last;i++){
   vector<G>images;vector<int>moves;vector<A>gs;set<G>seen;
   for(int j=0;j<int(actions.size());j++){
      auto v=actions[j].apply(a.data[i]);
      if(a.stab[i].size()>1&&!seen.insert(v).second)continue;
      images.push_back(v);moves.push_back(j);gs.push_back(graph(v));
   }
   assert(gs.size()*a.stab[i].size()==7680);
   tests+=gs.size()*hf.size();
   for(int j=0;j<int(hf.size());j++)for(int k=0;k<int(gs.size());k++){
        int n=rank27(hf[j],gs[k]);if(n>27)continue;
        raw++;
        bool doubled=false;
        if(b.stab[j].size()>1){
           G other=actions[b.stab[j][1]].apply(images[k]);
           if(other<images[k])continue;
           doubled=(other==images[k]);
        }
        Q q;
        for(int d=0;d<5;d++)q[d]=popcount(images[k][d])+popcount(b.data[j][d]);
        sort(q.begin(),q.end());stats[q][n-26]++;stats[q][2]+=doubled;
        Row r{uint16_t(i),uint16_t(j),uint16_t(moves[k]),uint16_t(n+64*doubled)};
        cout.write((char*)r.data(),8);rows++;
   }
 }
 cerr<<tests<<" "<<raw<<" "<<rows<<"\n";
 for(auto [q,z]:stats){
    for(auto x:q)cerr<<x<<" ";for(auto u:z)cerr<<u<<" ";cerr<<"\n";
 }
}

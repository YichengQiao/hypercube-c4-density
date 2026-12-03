struct Survey {
 vector<Move> acts;
 map<U,vector<int>> cache;
 Survey(){
   array<int,6>p{0,1,2,3,4,5};
   do{for(int i=0;i<64;i++)acts.emplace_back(p,i);}while(next_permutation(p.begin(),p.end()-1));
 }
 pair<G,int> classify(G g){
    U holes=~g[5];auto&choices=cache[holes];
    if(choices.empty()){
       U best=~0u;
       for(int i=0;i<7680;i++)if((i&32)==0){
          U key=0;
          for(U u=holes;u;u&=u-1)key|=1u<<acts[i].point[countr_zero(u)];
          if(key<best){choices.clear();best=key;}
          if(key==best)choices.push_back(i);
       }
    }
    G canon;canon.fill(~0u);int aut=0;
    for(int i:choices){
       G v=acts[i].apply(g);
       for(int j=0;j<2;j++){
          if(v<canon)canon=v,aut=0;
          aut+=v==canon;
          for(int d=0;d<5;d++)v[d]=rotl(v[d],16);
       }
    }
    assert(aut&&7680%aut==0);return{canon,7680/aut};
 }
};
Q key(G g){
 Q q;for(int i=0;i<5;i++)q[i]=popcount(g[i]);
 assert(accumulate(q.begin(),q.end(),0)==102&&popcount(g[5])==26);
 sort(q.begin(),q.end());return q;
}
int main(int argc,char**argv){
 assert(argc==2);ios::sync_with_stdio(false);cin.tie(nullptr);
 Survey s;map<Q,array<long,4>>count;int n;
 cin>>n;for(int k=0;k<n;k++){Q q;for(auto&i:q)cin>>i;count[q];}
 // Independently verify the distinct marked orbits and every omitted ordinary
 // edge of the saturated stream.
 ifstream f(argv[1],ios::binary);assert(f);G g;U vol;vector<G>sat;
 while(f.read((char*)&g,sizeof(g))){
   f.read((char*)&vol,4);assert(f);
   auto [x,v]=s.classify(g);assert(v==vol);
   assert(candidates(g).empty());auto &r=count.at(key(g));r[2]++;r[3]+=v;
   sat.push_back(x);
 }
 assert(f.eof());sort(sat.begin(),sat.end());assert(adjacent_find(sat.begin(),sat.end())==sat.end());
 sat.clear();sat.shrink_to_fit();
 // Every addable ordinary edge maps into a marked-26 size-129 prism.
 cin>>n;long tried=0;
 vector<tuple<G,int,int>>present;present.reserve(65729*103);
 while(n--){
   G s0;for(auto&w:s0)cin>>w;int volume;cin>>volume;
   array<int,6>p{0,1,2,3,4,5};int k=0;while(popcount(s0[k])!=26)k++;
   swap(p[k],p[5]);s0=Move(p,0).apply(s0);
   for(int i=0;i<5;i++)for(U u=s0[i];u;u&=u-1){
       tried++;G h=s0;h[i]^=u&-u;if(!count.contains(key(h)))continue;
       auto [x,v]=s.classify(h);present.emplace_back(x,v,volume/6);
   }
 }
 sort(present.begin(),present.end());long weighted=0;
 for(size_t j=0,k;j<present.size();j=k){
   auto [x,v,_]=present[j];long sum=0;
   for(k=j;k<present.size()&&get<0>(present[k])==x;k++){
      assert(get<1>(present[k])==v);sum+=get<2>(present[k]);
   }
   assert(sum==int(candidates(x).size())*v);
   weighted+=sum;auto &r=count.at(key(x));r[0]++;r[1]+=v;
 }
 cout<<tried<<" "<<present.size()<<" "<<weighted<<" "<<s.cache.size()<<endl;
 for(auto [q,r]:count){for(auto k:q)cout<<k<<" ";for(auto k:r)cout<<k<<" ";cout<<endl;}
}

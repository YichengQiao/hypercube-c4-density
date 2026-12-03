// Construct disjoint certificates: at every tree vertex of even depth,
// the subtree can still realize its full matching size without that site.
vector<W> forests(G common,int b){
  Graph core(common);int mate[64];fill(mate,mate+64,-1);
  U seen;
  auto aug=[&](auto&f,int i)->bool{
    while(U u=core.adj[i]&~seen){
      int k=countr_zero(u);seen|=1u<<k;int j=k+32;
      if(mate[j]<0||f(f,mate[j])){mate[i]=j;mate[j]=i;return true;}
    }
    return false;
  };
  for(int i=0;i<32;i++){seen=0;aug(aug,i);}
  vector<pair<W,W>>t;W used=0;
  for(int i=0;i<64;i++){
    if(mate[i]<0){W z=1ull<<i;used|=z;t.emplace_back(z,z);}
    else assert(mate[mate[i]]==i);
  }
  assert(popcount(used)==popcount(core.exposed(~0ull)));
  int slack=(popcount(used)-10)/2;assert(slack==1||slack==2);
  for(bool added=true;added;){
     added=false;
     for(auto &[pos,all]:t){
        W adjacent=hood<0,1,2,3,4,5>(common,pos)&~used;
        if(adjacent){
           int j=countr_zero(adjacent);assert(mate[j]>=0);
           W z=1ull<<mate[j],pair=z|(1ull<<j);assert(!(pair&used));
           pos|=z;all|=pair;used|=pair;added=true;
        }
     }
  }
  assert(!core.exposed(~used));
  sort(t.begin(),t.end(),[](auto x,auto y){
    return pair(popcount(x.first),x.first)>pair(popcount(y.first),y.first);
  });
  int k=slack==2?b:b-2;vector<W> bin(k);W total=0,mask=0;
  for(auto [pos,all]:t){
    assert(pos && !(pos&~all) && !(mask&all));mask|=all;
    for(W a=pos;a;a&=a-1)assert(!core.exposed(all^(a&-a)));
    auto target=min_element(bin.begin(),bin.end(),[](W x,W y){return popcount(x)<popcount(y);});
    *target|=pos;total|=pos;
  }
  assert(mask==used);vector<W>out;
  for(int i=0;i<k;i++){
     if(slack==1)out.push_back(total^bin[i]);
     else for(int j=0;j<i;j++)out.push_back(total^bin[i]^bin[j]);
  }
  return out;
}

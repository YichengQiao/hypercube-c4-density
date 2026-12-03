using Bits=uint64_t;
Bits bit87(int x){return Bits(1)<<x;}
vector<Bits> choices(G a,G b,int cap,vector<Move> &sym){
 Bits adj[64]={}; int mate[64];fill_n(mate,64,-1);
 for(int d=0;d<6;d++)for(U u=a[d]&b[d];u;u&=u-1){
  int x=vertex(countr_zero(u),d),y=x+(1<<d);
  adj[x]|=bit87(y);adj[y]|=bit87(x);
 }
 auto augment=[&](auto&&go,int x,Bits &mask)->bool{
  for(Bits w=adj[x]&~mask;w;w&=w-1){
   int y=countr_zero(w);if(mask&bit87(y))continue;mask|=bit87(y);
   if(mate[y]<0||go(go,mate[y],mask)){mate[y]=x;mate[x]=y;return true;}
  }
  return false;
 };
 for(unsigned x=0;x<64;x++)if(!(popcount(x)&1)){
   Bits mask=0;augment(augment,x,mask);
 }
 vector<Bits> slots,answers;Bits single=0;
 for(int i=0;i<64;i++){
   int j=mate[i];if(j<0){slots.push_back(bit87(i));single|=bit87(i);}
   else if(j>i){assert(mate[j]==i);slots.push_back(bit87(i)|bit87(j));}
 }
 assert(slots.size()==cap);
 auto paint=[&](auto&&go,Bits todo,Bits take,Bits add)->void{
   while(add){
     int x=countr_zero(add);Bits X=bit87(x);add^=X;
     if(X&take)continue;
     if(!(todo&X)||adj[x]&take)return;
     todo^=X;take|=X;
     for(Bits t=adj[x]&todo;t;t&=t-1){
       int y=countr_zero(t);todo^=bit87(y);
       if(mate[y]<0)return;
       add|=bit87(mate[y]);
     }
   }
   if(!todo){
      assert(popcount(take)==37);
      for(auto &s:sym){
        Bits z=0;for(Bits t=take;t;t&=t-1)z|=bit87(s.point[countr_zero(t)]);
        if(z<take)return;
      }
      answers.push_back(take);return;
   }
   int x=countr_zero(todo);assert(mate[x]>=0 && (todo&bit87(mate[x])));
   go(go,todo,take,bit87(x));go(go,todo,take,bit87(mate[x]));
 };
 auto drop=[&](auto&&go,int lo,Bits todo,int spare)->void{
   if(spare==0){paint(paint,todo,0,todo&single);return;}
   for(int i=lo;i<=cap-spare;i++)go(go,i+1,todo^slots[i],spare-1);
 };
 drop(drop,0,~Bits(0),cap-37);
 sort(answers.begin(),answers.end());assert(!answers.empty()&&adjacent_find(answers.begin(),answers.end())==answers.end());
 return answers;
}

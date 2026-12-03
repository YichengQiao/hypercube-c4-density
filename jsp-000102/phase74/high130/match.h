struct Match {
 U free=~0u,Lfree=~0u;
 int n=0,to[32],from[32];
 Match(A const&a,int stop=32){
    U bad=0;
    for(int i=0;i<32;i++){
       U t=a[i]&free;
       if(t){int j=countr_zero(t);from[j]=i;free^=1u<<j;if(++n>stop)return;}
       else bad|=1u<<i;
    }
    auto aug=[&](auto&self,U&vis,int i)->bool{
       if(U t=a[i]&free){int j=countr_zero(t);free^=1u<<j;from[j]=i;return true;}
       while(U t=a[i]&~vis){int j=countr_zero(t);vis|=1u<<j;if(self(self,vis,from[j])){from[j]=i;return true;}}
       return false;
    };
    for(;bad;bad&=bad-1){U vis=0;if(aug(aug,vis,countr_zero(bad))&&++n>stop)return;}
    for(U j=~free;j;j&=j-1){int k=countr_zero(j);to[from[k]]=k;Lfree^=1u<<from[k];}
 }
 // All maximum independent sets include any unmatched left or right
 // vertex, hence also every alternatingly reachable vertex on that side.
 W core(A const&a){
   U x=Lfree,y=free;
   for(U z=x;z;){
      int i=countr_zero(z);z&=z-1;
      for(U v=a[i];v;v&=v-1){
         assert(!(v&free));U b=1u<<from[countr_zero(v)];z|=b&~x;x|=b;
      }
   }
   U active=~Lfree;
   while(true){
      U before=y;
      for(U v=active;v;v&=v-1){int i=countr_zero(v);if(a[i]&y){y|=1u<<to[i];active^=1u<<i;}}
      if(y==before)break;
   }
   return W(x)|(W(y)<<32);
 }
 U essential(A const&a){
   // A maximum matching is already known. Detect matched edges on
   // alternating cycles and on equal-size alternating open paths.
   U T[32]={},flags=0;
   W c=core(a);
   for(U v=~Lfree;v;v&=v-1){
      int i=countr_zero(v);if(c>>i&1 || c>>(32+to[i])&1)continue;
      flags|=1u<<i;
      for(U h=a[i]&~(free|(1u<<to[i]));h;h&=h-1)
         T[i]|=1u<<from[countr_zero(h)];
   }
   for(U r=flags;r;r&=r-1){
      int k=countr_zero(r);
      for(U v=flags;v;v&=v-1){int i=countr_zero(v);if(T[i]>>k&1)T[i]|=T[k];}
   }
   for(U v=flags;v;v&=v-1){int i=countr_zero(v);if(T[i]>>i&1)flags^=1u<<i;}
   return flags;
 }
};


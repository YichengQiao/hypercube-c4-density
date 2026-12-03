struct Visit {
 G layers[2],mat[2]={};W adj[64]={},holes;
 Graph core;
 Visit(G a,G b):layers{a,b},core(joint(a,b)){
   for(int i=0;i<32;i++){
      adj[i]=W(core.adj[i])<<32;
      for(U w=core.adj[i];w;w&=w-1)adj[32+countr_zero(w)]|=1ull<<i;
   }
   holes=W(~a[5])|(W(~b[5])<<32);
   for(int i=0;i<2;i++)for(int d=0;d<5;d++)for(U r=layers[i][d];r;r&=r-1){
       int x=countr_zero(r),j=(popcount(U(x))&1)^1;
       int slot=(i<<4)|(x% (1<<d))|((x>>(d+1))<<d);
       mat[j][d]|=1U<<slot;
   }
 }
 void save(W picked){
   W block=picked;
   for(W z=picked;z;z&=z-1)block|=adj[countr_zero(z)];
   if(block!=~0ull)return; // covered by a larger independent set
   assert(popcount(picked)<=37&&popcount(picked)>=36);
   mat[0][5]=mat[1][5]=0;
   for(W z=picked;z;z&=z-1){
      int i=countr_zero(z),addr=i&31,j=1^(i>>5)^(popcount(U(addr))&1);
      mat[j][5]|=1u<<addr;
   }
   cout<<holes;
   for(auto a:mat)for(auto v:a)cout<<" "<<v;
   for(int d=0;d<5;d++)cout<<" "<<popcount(mat[0][d])+popcount(mat[1][d]);
   cout<<" 36\n";
 }
 void search(W free,W picked){
   int k=36-popcount(picked);
   if(!free){if(k<=0)save(picked);return;}
   W open=core.exposed(free);int cap=(popcount(free)+popcount(open))/2;
   if(cap<k)return;
   if(open&&cap==k){
      W bad=open;for(W z=open;z;z&=z-1)bad|=adj[countr_zero(z)];
      search(free&~bad,picked|open);return;
   }
   int d=0,i=0;W unit=0;
   for(W z=free;z;z&=z-1){
      int j=countr_zero(z),e=popcount(adj[j]&free);
      if(!e)unit|=1ull<<j;
      if(e>d)i=j,d=e;
   }
   if(unit){search(free&~unit,picked|unit);return;}
   W u=1ull<<i;search(free^u,picked);search((free^u)&~adj[i],picked|u);
 }
};
long cases=0;
void each(G a,G b){
 if((cases++%STEP)!=0)return;
 Visit(a,b).search(~0ull,0);
}

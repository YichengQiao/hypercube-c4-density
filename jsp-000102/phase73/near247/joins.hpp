struct Count{
 Graph g;W neighbors[64]={};long nodes=0,jobs=0;
 Count(G a,G b):g(joint(a,b)){
   for(int i=0;i<32;i++){
     neighbors[i]=W(g.adj[i])<<32;
     for(U v=g.adj[i];v;v&=v-1)neighbors[32+countr_zero(v)]|=1ull<<i;
   }
 }
 void run(W avail,int k){
   if(++nodes>30000||popcount(avail)<k)return;
   if(!k){jobs++;return;}
   W open=g.exposed(avail);
   int possible=(popcount(avail)+popcount(open))/2;
   if(possible<k)return;
   if(open&&possible==k){
      W blocked=open;
      for(W v=open;v;v&=v-1) blocked|=neighbors[countr_zero(v)];
      run(avail&~blocked,k-popcount(open));return;
   }
   int degree=-1,id=0;
   for(W v=avail;v;v&=v-1){
       int j=countr_zero(v),d=popcount(neighbors[j]&avail);
       if(d>degree)degree=d,id=j;
   }
   W rest=avail^(1ull<<id);
   run(rest,k);run(rest&~neighbors[id],k-1);
 }
};
long seen=0,over=0,small=0,fit37=0,full=0,jobs=0,largest=0;
void instance(G a,G b){
 if(++seen % 100!=1)return;
 Count q(a,b);int maxn=32+popcount(q.g.exposed(~0ull))/2;
 if(maxn>=37)fit37++;
 q.run(~0ull,36);jobs+=q.jobs;largest=max(largest,q.jobs);
 if(q.nodes>30000)over++;
 full++;
}

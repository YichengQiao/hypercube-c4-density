long exact36=0,max36=0,max37=0,linked=0;
ifstream inFile;
void record(const Visit &q,W picked){
 // Re-read actual exported data and reconstruct all six-cube edges from it.
 W holes;inFile>>holes;
 G normal[2],layers[2]={};
 for(auto &w:normal)for(auto &x:w)inFile>>x;
 W actual=0;
 for(int j=0;j<6;j++){
   int c;inFile>>c;assert(popcount(normal[0][j])+popcount(normal[1][j])==c+(j==5&&popcount(picked)==37));
   for(int l=0;l<2;l++)for(int x=0;x<64;x++)if(!(x>>j&1)){
     int s=x% (1<<j) + ((x>>(j+1))<<j);
     if(!(normal[l][j]>>s&1))continue;
     int u=(x&31)+(l<<5);
     if(j==5)actual|=1ull<<((u&31)+32*((popcount(U(u))&1)^1));
     else layers[x>>5][j]|=1u<<((u% (1<<j))+((u>>(j+1))<<j));
   }
 }
 layers[0][5]=~holes;layers[1][5]=~(holes>>32);
 assert(inFile&&actual==picked&&base.push(layers[0])==q.layers[0]&&base.push(layers[1])==q.layers[1]);
 for(W r=picked;r;r&=r-1)assert(!(picked&q.adj[countr_zero(r)]));
}
// Enumerate every exact independent set without any maximality restriction.
// Work in the reverse site order at all ties.
void all(const Visit&q,W a,W x,set<W>& todo){
  int k=36-popcount(x);if(k==0){assert(todo.erase(x)==1);++exact36;return;}
  if(k>popcount(a))return;
  W unc=q.core.exposed(a);
  int margin=popcount(a)+popcount(unc)-2*k;
  if(margin<0)return;
  if(unc&&!margin){
    W avail=a&~unc;for(W v=unc;v;v&=v-1)avail&=~q.adj[countr_zero(v)];
    all(q,avail,x|unc,todo);return;
  }
  int high=-1,pos=-1;for(W v=a;v;v&=v-1){
    int i=countr_zero(v),cnt=popcount(q.adj[i]&a);
    if(cnt>=high)high=cnt,pos=i;}
  W bit=1ull<<pos;
  all(q,a&~(bit|q.adj[pos]),x|bit,todo);all(q,a^bit,x,todo);
}
void each(G a,G b){
  Visit q(a,b);q.search(~0ull,0);set<W>allsets;
  for(W picked:q.emitted){
    record(q,picked);
    if(popcount(picked)==36){max36++;allsets.insert(picked);}
    else{max37++;for(W v=picked;v;v&=v-1)allsets.insert(picked^(v&-v));}
  }
  all(q,~0ull,0,allsets);assert(allsets.empty());linked++;
}

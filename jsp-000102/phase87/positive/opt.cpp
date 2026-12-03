// Appended to other3/finish.cpp up to bool greedy, for orient,flip,shift.
int best=65;
long trials=0,searches=0;
int value(V c){
 trials++;
 W occupied[2]={};
 int mate[64];
 for(int j=0;j<7;j++){
   W w=c[j]&~occupied[0]&~flip(occupied[1],j);
   occupied[0]|=w;occupied[1]|=flip(w,j);
   while(w){int x=countr_zero(w);w&=w-1;mate[x^shift(j)]=x;}
 }
 int m=popcount(occupied[0]);if(m>=best)return m;
 searches++;
 W adj[64]={};
 for(int i=0;i<7;i++)for(W w=c[i];w;w&=w-1){
   int x=countr_zero(w);adj[x]|=1ull<<(x^shift(i));
 }
 W free=~occupied[1],visited;
 auto dfs=[&](auto&&rec,int x)->bool{
   if(W d=adj[x]&free){
     int y=countr_zero(d);free^=1ull<<y;mate[y]=x;return true;
   }
   while(W w=adj[x]&~visited){
     int y=countr_zero(w);visited|=1ull<<y;
     if(rec(rec,mate[y])){mate[y]=x;return true;}
   }
   return false;
 };
 for(W w=~occupied[0];w;w&=w-1){
   visited=0;
   if(dfs(dfs,countr_zero(w))&&++m>=best)break;
 }
 return m;
}
int main(){
 for(int d=0;d<7;d++)for(int a=0;a<64;a++)if(!(a>>d&1))masks[d]|=1ull<<a;
 P id{0,1,2,3,4,5,6};int k,n,f;cin>>k>>n>>f;
 vector<V>near(n);
 for(auto&v:near){for(W&x:v)cin>>x;v=orient(v,id,0);}
 array<int,4> win;
 for(int d=0;d<f;d++){
   V F;for(auto&w:F)cin>>w;
   for(int t=0;t<(k==3?4:2);t++){
     P p=id;if(t&1)swap(p[1],p[2]);if(t&2)swap(p[4],p[5]);
     for(int x=0;x<128;x++){
       V b=orient(F,p,x);
       for(int j=0;j<n;j++){
         V c;for(int i=0;i<7;i++)c[i]=b[i]&near[j][i];
         int m=value(c);
         if(m<best){best=m;win={j,d,t,x};}
       }
     }
   }
 }
 assert(cin);cout<<trials<<" "<<searches<<" "<<best;for(int t:win)cout<<" "<<t;cout<<endl;
}

struct Point{ W avail,MIS,must,unpaired; int n;};
struct Solver{
 U adj[32]={},rev[32]={};
 Solver(G f,G g){for(int i=0;i<6;i++)for(U z=f[i]&g[i];z;z&=z-1){
     int x=countr_zero(z),y=x^((1<<i)>>1);adj[x]|=1u<<y;rev[y]|=1u<<x;
 }}
 Point evaluate(W v)const{
    U side[2]={U(v),U(v>>32)}, un[2]={side[0],side[1]},seen;
    int pair[2][32];for(auto &row:pair)fill_n(row,32,-1);
    auto aug=[&](auto &self,int i)->bool{
       while(U w=adj[i]&side[1]&~seen){
         int k=countr_zero(w);seen|=1u<<k;
         if(pair[1][k]<0||self(self,pair[1][k])){
           pair[1][k]=i;pair[0][i]=k;return true;}}
       return false;
    };
    for(U s=side[0];s;s&=s-1){int i=countr_zero(s);seen=0;if(aug(aug,i))un[0]^=1u<<i;}
    for(U s=side[0]^un[0];s;s&=s-1){int i=countr_zero(s),k=pair[0][i];assert(k>=0&&pair[1][k]==i&&(adj[i]>>k&1));un[1]^=1u<<k;}
    U force[2],ban[2];
    for(int i:{0,1}){
        int j=i^1;U free=side[j],todo=un[i],taken=todo;
        while(todo){
           int x=countr_zero(todo);todo&=todo-1;
           U nb=(i?rev[x]:adj[x])&free;free^=nb;
           for(;nb;nb&=nb-1){
               int k=pair[j][countr_zero(nb)];assert(k>=0);
               U bit=1u<<k;
               if(!(bit&taken)){taken|=bit;todo|=bit;}
           }
        }
        force[i]=taken;ban[j]=side[j]^free;
    }
    W mis=W(force[0])|(W(side[1]^ban[1])<<32);
    W must=W(force[0])|(W(force[1])<<32), open=W(un[0])|(W(un[1])<<32);
    int size=popcount(v)-popcount(side[0]^un[0]);
    assert(popcount(mis)==size&&!(must&~mis)&&!(open&~must));
    return {v,mis,must,open,size};
 }
};
struct Node{
  G graph;Solver s;Point initial;
  Node(G x,G near):graph(x),s(x,near),initial(s.evaluate(~0ull)){}
};
long nodes=0,hist[20]={};
int evaluate(const Node &x,const Node &y,W h,int budget){
  Solver Y(x.graph,y.graph);const Solver* sol[3]={&x.s,&y.s,&Y};
  W ban=0;
  if(x.initial.n+y.initial.n==85)ban=x.initial.must&y.initial.must&h;
  auto go=[&](auto&self,array<Point,3> p)->int{
    if(--budget<0)return 2;
    nodes++;
    int sx=p[0].n+p[1].n-85,sy=p[2].n-36;
    if(sx<0||sy<0)return 0;
    W overlap=h&p[0].MIS&p[1].MIS&p[2].MIS;
    if(!overlap){cerr<<"FOUND "<<p[0].MIS<<" "<<p[1].MIS<<" "<<p[2].MIS<<endl;return 1;}
    W force[3]={sx?0:p[0].must,sx?0:p[1].must,sy?0:p[2].must};
    W red=h;
    for(int i=0;i<3;i++)red&=force[i]|p[i].unpaired;
    if(popcount(red)>sx+sy)return 0;
    for(int i=2;i>=0;--i){
      W b=h&p[i].avail&force[(i+1)%3]&force[(i+2)%3];
      if(b&force[i])return 0;
      if(!b)continue;
      p[i]=sol[i]->evaluate(p[i].avail&~b);return self(self,p);
    }
    W v=overlap&(force[0]|force[1]|force[2]);
    if(!v)v=overlap&red;if(!v)v=overlap;W bit=v&-v;
    for(int i=0;i<3;i++)if(!(bit&force[i])){
        auto rem=p;rem[i]=sol[i]->evaluate(p[i].avail^bit);
        int ans=self(self,rem);if(ans)return ans;
    }
    return 0;
  };
  return go(go,{x.initial,y.initial,Y.evaluate(~ban)});
}

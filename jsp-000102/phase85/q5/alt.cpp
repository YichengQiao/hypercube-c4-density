struct Pl{Graph g;U force;int score;};
struct Case{int j,n[4],L[4],C[4];};
// The 16 by 16 adjacency matrix has both shores indexed by the low
// four bits. Generate all translations by simultaneously flipping a
// bit of row and column. Transpose for the shore-reversing translations.
void shift(Graph x,Graph *out){
 out[0]=x;out[16]=Graph{};
 for(int i=0;i<16;i++)for(U v=x[i];v;v&=v-1)out[16][countr_zero(v)]|=1u<<i;
 for(int offset:{0,16})for(int k:{1,2,4,8}){
    U lo=65535/((1<<k)+1);
    for(int r=offset;r<offset+k;r++)for(int i=0;i<16;i++){
      U v=out[r][i^k];
      out[r+k][i]=((v&lo)<<k)|((v>>k)&lo);
    }
 }
}
int greedy(Graph a,Graph b,U ban){
 U right=65535^(ban>>16),left=65535&~ban;int l=popcount(left);
 for(U w=left;w;w&=w-1){int i=countr_zero(w);U v=a[i]&b[i]&right;right^=v&-v;}
 return l+popcount(right);
}
int main(int ac,char**av){
 V p{0,1,2,3,4};do{for(int k=0;k<32;k++)ops.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()-1));
 gr.resize(2);
 int nb;cin>>nb;map<V,int>labels;int eps[256];
 for(int i=0;i<nb;i++){
  V v;for(auto&s:v)cin>>s;
  labels[v]=i;eps[i]=68-accumulate(v.begin(),v.end(),0)-v[4];
 }
 int id;cin>>id;Graph far[4];U link[4]={};
 const bool siblings=id==51||id==52;
 for(auto&t:far){G f;for(auto&i:f)cin>>i;t=graph(f);}
 for(int i=0;i<4;i++){
    U w;cin>>w;for(int j=0;j<32;j++)if(w>>xx(j)&1)link[i]|=1u<<j;
 }
 int n;cin>>n;vector<Case>r(n);int cap[4][256]={};
 for(auto&t:r){
    cin>>t.j;for(int&i:t.n)cin>>i;
    int slack=43;
    for(int&i:t.L)cin>>i,slack-=i;
    for(int&i:t.C)cin>>i;
    for(int i=0;i<4;i++){int &b=cap[i][t.n[i]];b=max(b,t.L[i]+slack);}
 }
 int maxgap=atoi(av[1]),limit=atoi(av[2]);vector<Pl>bank[4][256];
 for(gap=0;gap<=maxgap;gap++){
  small.clear();seen.clear();
  for(U h=1;h<65536;h++)if(popcount(h)>=2&&popcount(h)<=4)lessChart(h);
  long count=0;
  for(auto N:small){
      for(int k=0;k<768;k+=32){
        int j=labels.at(spec(ops[k].apply(N)));
        if(!(cap[0][j]|cap[1][j]|cap[2][j]|cap[3][j]))continue;
        Graph images[32];if(id==52)shift(graph(ops[k].apply(N)),images);
        for(int l=k;l<k+32;l++){
          Graph x=id==52?images[xx(l-k)]:graph(ops[l].apply(N));
          if(id==52&&gap==0)assert(x==graph(ops[l].apply(N)));
          gr[0]=x;
          for(int i=0;i<4;i++){
             if(!cap[i][j]||greedy(x,far[i],0)<32-cap[i][j]||bound(x,far[i])<32-cap[i][j])continue;
             gr[1]=far[i];Link K(0,1);U ban=0;
             if((id==70||id==52)&&i==0){
                // Far 69 already excluded. Heavy slot 20 has chamber index 5.
                assert(xx(5)==5 && xx(21)==21 && !(far[i][5]>>5&1));
                if(!(x[5]>>5&1))continue;
                ban=K.adj[5]|K.adj[21];
             }
             if(siblings&&i>=2)ban=K.adj[5];
             auto t=K.match(ban);
             if(32-t.cap>cap[i][j]){assert(ban);continue;}
             bank[i][j].push_back({x,t.force,32-t.cap});count++;
          }
        }
      }
  }
  cerr<<gap<<" "<<count<<endl;
 }
 for(auto&row:bank)for(auto&v:row)sort(v.begin(),v.end(),[](auto&x,auto&y){return tie(x.score,x.g)<tie(y.score,y.g);}),
    v.erase(unique(v.begin(),v.end(),[](auto&x,auto&y){return x.g==y.g;}),v.end());
 long calls=0;int C[4];
 int X[4]={0,2,0,1},Y[4]={1,3,2,3},quota[4]={38,38,40,40};
 for(auto t:r){
  int count=0,m=0;for(int i=0;i<4;i++)m+=eps[t.n[i]]<=maxgap;
  array<const Pl*,4>ch{};
#include "seal.inc"
  int cp[4]; auto rec=[&](auto &rec,int rem,int slack,array<int,4>a)->bool{
    int id=-1;long best=LONG_MAX;
    if(!rem)return ac==3 || complete();
    for(int i=0;i<4;i++)if(!ch[i]&&eps[t.n[i]]<=maxgap){
      auto&v=bank[i][t.n[i]];
      int n=upper_bound(v.begin(),v.end(),cp[i],[](int x,auto&y){return x<y.score;})-lower_bound(v.begin(),v.end(),cp[i],[](auto&y,int x){return x>y.score;});
      long sz=long(n)*(ch[i^3]&&!ch[i^1]&&!ch[i^2]?50:1);
      if(sz<best)best=sz,id=i;
    }
    auto&v0=bank[id][t.n[id]];
    for(auto it=lower_bound(v0.begin(),v0.end(),cp[id],[](auto&y,int x){return x>y.score;});it!=v0.end()&&it->score==cp[id];++it){
        auto&x=*it;
        int s=slack;
        if(++count>limit)return true;
        ch[id]=&x;auto b=a;bool ok=true;U force[4]={};
        for(int j=0;j<4&&ok;j++){
           auto u=ch[X[j]],v=ch[Y[j]];
           if(!u||!v)continue;
           if(id!=X[j]&&id!=Y[j]&&s==slack&&rem>1)continue;
           U ban=s==0?(link[j]&u->force&v->force):0;
           if(siblings&&j==1){
               assert(!(link[j]>>5&1));
               ban|=U(u->g[5]&v->g[5])<<16;
           }
           int lo=quota[j]-b[j^1];
           if(greedy(u->g,v->g,ban)<lo)ok=false;
           else if(!ban&&rem>1)b[j]=bound(u->g,v->g),ok=b[j]>=lo;
           else{
              gr[0]=u->g;gr[1]=v->g;auto w=Link(0,1).match(ban);
              b[j]=w.cap;force[j]=w.force;ok=b[j]>=lo;
           }
        }
        if(ok&&rem==1&&b[0]+b[1]==38&&b[2]+b[3]==40&&(force[0]&force[1]&force[2]&force[3]))ok=false;
        if(ok&&rec(rec,rem-1,s,b))return true;
        ch[id]=nullptr;
    }
    return false;
  };
  auto prices=[&](auto&self,int rem,int k)->bool{
    if(k==4)return rec(rec,m,rem,{t.C[0],t.C[1],t.C[2],t.C[3]});
    int lim=eps[t.n[k]]<=maxgap?rem:0;
    for(int e=0;e<=lim;e++){
       cp[k]=t.L[k]+e;if(self(self,rem-e,k+1))return true;
    }
    return false;
  };
  bool live=prices(prices,43-accumulate(t.L,t.L+4,0),0);
  calls+=count;cout<<t.j<<" "<<m<<" "<<count<<" "<<(live?1+(count>limit):0)<<"\n";
 }
 cerr<<"calls "<<calls<<endl;
}

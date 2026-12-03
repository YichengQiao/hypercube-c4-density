using Layer=array<unsigned char,128>;
struct Star {
 vector<int> best;int delta;
 Star(){}Star(Layer g,int x){
    int ban[7]{},score=-1;
    for(int i=0;i<7;i++)for(int j=0;j<i;j++)if((g[x^(1<<i)]>>j&1)&&(g[x^(1<<j)]>>i&1))ban[i]|=1<<j;
    for(int mask=0;mask<128;mask++){
        int a=wt(mask);if(a<score)continue;
        bool ok=true;for(int i=0;i<7;i++)if(mask>>i&1 && (mask&ban[i]))ok=false;
        if(!ok)continue;
        if(a>score)best.clear(),score=a;best.push_back(mask);
    }
    delta=score-wt(g[x]);assert(delta>=0);
 }
};
using W=uint64_t;
inline int low(W a){return countr_zero(a);}
constexpr auto lut=[]{
 array<array<W,128>,64>r{};
 for(int i=0;i<64;i++)for(int z=0;z<128;z++)for(int j=0;j<7;j++)
    if(z>>j&1)r[i][z]|=1ull<<((i^(1<<j))&63);
 return r;
}();
int matching(const Layer&a,const Layer&b,int shift,int target){
 W free=~0ull,miss=0,adj[64];int k=0,mate[64];
 for(int j=0;j<64;j++){
    int x=j+64*(wt(j)&1);W z=lut[j][a[x]&b[x^shift]];adj[j]=z;
    if(z&free){int h=low(z&free);mate[h]=j;free^=1ull<<h;if(++k>=target)return k;}
    else miss|=1ull<<j;
 }
 auto go=[&](auto&self,int x,W&seen)->bool{
    if(adj[x]&free){int u=low(adj[x]&free);mate[u]=x;free^=1ull<<u;return true;}
    while(W m=adj[x]&~seen){
        int v=low(m);seen|=1ull<<v;
        if(self(self,mate[v],seen)){mate[v]=x;return true;}
    }
    return false;
 };
 for(;miss;miss&=miss-1){W seen=0;if(go(go,low(miss),seen)&&++k>=target)return k;}
 return k;
}
void fix(Layer&v,int x,int z){
 for(int k=z^v[x];k;k&=k-1)v[x^(k&-k)]^=k&-k;
 v[x]=z;
}
int main(int argc,char**argv){
 assert(argc==3);int mode=atoi(argv[1]);int seeds;cin>>seeds;
 for(int s=0;s<seeds;s++){
   Graph g{};for(int i=0;i<682;i++){int x,y;cin>>x>>y;flip(g,x,x^y);}
   Stat start(g);assert(!start.full&&start.e==682);
   for(int c=0;c<8;c++){
     int b=1<<c,carry=682-start.counts[c]+128;
     Layer a,y;auto expand=[&](int x){return(x&(b-1))+((x&~(b-1))<<1);};
     auto cut=[&](int z){return(z&(b-1))+((z>>1)&~(b-1));};
     int da=0,db=0;array<Star,128>as,ys;
     for(int j=0;j<128;j++){
        a[j]=cut(g[expand(j)]);y[j]=cut(g[expand(j)|b]);
     }
     for(int j=0;j<128;j++){
        as[j]=Star(a,j);ys[j]=Star(y,j);
        da=max(da,as[j].delta);db=max(db,ys[j].delta);
     }
     int req=carry+2+da+db-682;
     array<int,7>axes{0,1,2,3,4,5,6};long perms=0,placements=0,full=0,raw=0;
     do{
       Layer h{},w{};for(int x=1;x<128;x++)h[x]=h[x&(x-1)]^(1<<axes[low(x)]);
       for(int x=0;x<128;x++)w[h[x]]=h[y[x]];perms++;
       for(int t=0;t<128;t++){
          int r=matching(a,w,t,req);if(r>=req)continue;
          placements++;
          for(int x=0;x<128;x++)for(int v=0;v<128;v++){
             int goal=carry+as[x].delta+ys[v].delta-682;
             if(r>=goal+2)continue;
             raw+=as[x].best.size()*ys[v].best.size();
             if(!mode)continue;
             for(int z:as[x].best)for(int d:ys[v].best){
                int drop=(z!=a[x])+(d!=y[v]);
                if(x==(h[v]^t))drop=min(drop,1);
                if(r>=goal+drop)continue;
                Layer l=a,rgt=w;fix(l,x,z);fix(rgt,h[v],h[d]);full++;
                if(matching(l,rgt,t,goal)<goal){
                    Graph ans{};
                    for(int i=0;i<128;i++){ans[expand(i)]=expand(l[i]);ans[expand(i)|b]=expand(rgt[i^t]);}
                    optimize(ans,b,-1);Stat win(ans);assert(win.e>=683&&!win.full);
                    save(ans,argv[2]);cout<<"FOUND\n";return 0;
                }
             }
          }
       }
     }while(next_permutation(axes.begin(),axes.end()));
     cout<<s<<" "<<c<<" "<<da<<" "<<db<<" "<<perms*128<<" "<<placements<<" "<<raw<<" "<<full<<endl;
   }
 }
}

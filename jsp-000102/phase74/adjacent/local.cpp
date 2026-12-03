struct Cpair{
 int x,y,z,w,e;
};
struct Data {
 Layer g;vector<Cpair> entries;
 Data(Layer seed):g(seed){
   // Include singleton centres.
   for(int x=0;x<128;x++){
      Star s(g,x);
      for(int z:s.best)if(z!=g[x])entries.push_back({x,-1,z,0,s.delta});
   }
   for(int x=0;x<128;x++)for(int y=x+1;y<128;y++)if(wt(x^y)<=2)two(x,y);
 }
 vector<int> allowed(int x,int y){
    int ban[7]{},ok[128]={1};
    for(int i=0;i<7;i++)for(int j=0;j<i;j++){
       int mask=(1<<i)+(1<<j);
       if(((x^y)&mask)==(x^y))continue;
       if((g[x^(1<<i)]>>j&1)&&(g[x^(1<<j)]>>i&1))ban[i]|=1<<j;
    }
    vector<int> v{0};
    for(int a=1;a<128;a++){
       int top=31-countl_zero(unsigned(a));
       if(ok[a^(1<<top)]&&!(a&ban[top]))ok[a]=1,v.push_back(a);
    }
    return v;
 }
 void two(int x,int y){
    int f=x^y,b=wt(f)==1?f:0,mask=0;
    if(b)for(int i=1;i<=64;i*=2)if(i!=b&&(g[x^i]&b))mask|=i;
    int old=wt(g[x])+wt(g[y]&~b),mx=old;
    vector<int>a=allowed(x,y),c=allowed(y,x);vector<Cpair> all;
    for(int z:a)for(int w:c){
       if(b&&(((z^w)&b)||((z&b)&&(z&w&mask))))continue;
       if(!b&&(z&w&f)==f)continue;
       int score=wt(z)+wt(w&~b);if(score<mx-1)continue;
       mx=max(mx,score);all.push_back({x,y,z,w,score});
    }
    for(auto q:all){
       if(q.e<mx-1)continue;
       // If only one star is edited, the singleton reduction applies.
       if(!((q.z^g[x])&~b)||!((q.w^g[y])&~b))continue;
       bool skip=false;
       if(q.e<mx)for(auto v:all)if(v.e==mx){
           int z=v.z&~q.z&~b,w=v.w&~q.w&~b;
           if(!z||!w||(!b&&wt(z)==1&&wt(w)==1&&(x^z)==(y^w))){
              skip=true;break;
           }
       }
       if(!skip){q.e-=old;entries.push_back(q);}
    }
 }
};
struct Family{
 vector<Option>v;int credit;
 Family(Layer g){
   Data d(g);int e=0;for(auto u:g)e+=wt(u);e/=2;
   v.push_back({g,{},e});credit=e;
   int num[3]={},bound=-1;
   for(auto b:d.entries){
      num[b.y<0?0:wt(b.x^b.y)]++;
      if(b.y>=0&&bound<0)bound=v.size();
      int top=bound<0?v.size():bound;
      for(int i=0;i<top;i++){
         bool ok=true;
         for(int x:v[i].used)if(wt(x^b.x)<3||(b.y>=0&&wt(x^b.y)<3))ok=false;
         if(!ok)continue;
         auto z=v[i];z.used.push_back(b.x);fix(z.g,b.x,b.z);
         if(b.y>=0){z.used.push_back(b.y);fix(z.g,b.y,b.w);}
         z.e+=b.e;credit=max(credit,z.e+int(z.used.size()));v.push_back(z);
         if(v.size()>200000)abort();
      }
   }
   cerr<<num[0]<<" "<<num[1]<<" "<<num[2]<<" "<<v.size()<<" "<<credit-e<<endl;
 }
};

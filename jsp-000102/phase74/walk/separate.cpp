struct Option{
 Layer g;
 vector<int> used;
 int e;
};
struct Bank{
 vector<Option>v;
 int credit;
 Bank(Layer g){
    int e=0;for(int x:g)e+=wt(x);assert(!(e&1));e/=2;
    v.push_back({g,{},e});credit=e;
    for(int i=0;i<128;i++){
       Star s(g,i);int old=int(v.size());
       for(int z:s.best){
          if(z==g[i])continue;
          for(int j=0;j<old;j++){
             Option o=v[j];bool ok=true;
             for(int x:o.used)if(wt(x^i)<=2)ok=false;
             if(!ok)continue;
             fix(o.g,i,z);o.used.push_back(i);o.e+=s.delta;
             credit=max(credit,o.e+int(o.used.size()));
             v.push_back(o);
          }
       }
    }
 }
};
int main(int argc,char**argv){
 assert(argc==3);bool pilot=atoi(argv[1]);int n;cin>>n;
 vector<Graph>seeds(n);
 for(auto&g:seeds){
   for(int i=0;i<682;i++){int x,y;cin>>x>>y;flip(g,x,x^y);}
   Stat st(g);assert(!st.full&&st.e==682);
 }
 for(int c=0;c<(pilot?1:8);c++){
   int b=1<<c;
   auto ex=[&](int x){return(x&(b-1))+((x&~(b-1))<<1);};
   auto cut=[&](int z){return(z&(b-1))+((z>>1)&~(b-1));};
   vector<Bank>bank;
   for(auto g:seeds)for(int side:{0,b}){
      Layer x;
      for(int i=0;i<128;i++)x[i]=cut(g[ex(i)|side]);
      bank.emplace_back(x);
   }
   for(int i=0;i<int(bank.size());i++)for(int j=i;j<int(bank.size());j++){
      auto&A=bank[i];auto&B=bank[j];
      int req=A.credit+B.credit+128-682;
      array<int,7>p{0,1,2,3,4,5,6};
      long count=0,trials=0,checks=0;
      do{
         Layer h{},v;
         for(int x=1;x<128;x++)h[x]=h[x&(x-1)]^(1<<p[low(x)]);
         for(int x=0;x<128;x++)v[h[x]]=h[B.v[0].g[x]];
         for(int t=0;t<128;t++){
            int r=matching(A.v[0].g,v,t,req);count++;
            if(r>=req)continue;
            trials++;
            for(auto&l:A.v)for(auto&y:B.v){
               int target=l.e+y.e+128-682;
               if(r>=int(target+l.used.size()+y.used.size()))continue;
               Layer m;
               for(int x=0;x<128;x++)m[h[x]^t]=h[y.g[x]];
               checks++;
               if(matching(l.g,m,0,target)<target){
                 Graph ans{};
                 for(int k=0;k<128;k++){ans[ex(k)]=ex(l.g[k]);ans[ex(k)|b]=ex(m[k]);}
                 optimize(ans,b,-1);Stat win(ans);assert(win.e>=683&&!win.full);
                 save(ans,argv[2]);cout<<"FOUND\n";return 0;
               }
            }
         }
      }while(next_permutation(p.begin(),p.end()));
      cout<<c<<" "<<i<<" "<<j<<" "<<A.v.size()<<" "<<B.v.size()<<" "<<req<<" "<<count<<" "<<trials<<" "<<checks<<endl;
   }
 }
}

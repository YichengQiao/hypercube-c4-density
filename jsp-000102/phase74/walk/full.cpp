using View=array<W,7>;
View view(const Layer&g){
 View z{};
 for(int i=0;i<64;i++){
   int x=i+64*(wt(i)&1);
   for(int j=g[x];j;j&=j-1)z[low(j)]|=1ull<<i;
 }
 return z;
}
W swapbit(W z,int d){
 if(d==6)return z;
 W lo=~0ull/((1ull<<(1<<d))+1);
 return (z&lo)<<(1<<d)|((z>>(1<<d))&lo);
}
template<int...D> int greedy(View x,View y){
 W l=~0ull,r=~0ull;
 auto tryit=[&](int d){
   W t=l&x[d]&y[d]&swapbit(r,d);l^=t;r^=swapbit(t,d);
 };
 (tryit(D),...);return 64-popcount(l);
}
int main(int argc,char**argv){
 assert(argc==3);bool pilot=atoi(argv[1]);int n;cin>>n;
 vector<Graph>seeds(n);
 for(auto&g:seeds){
   for(int i=0;i<682;i++){int x,y;cin>>x>>y;flip(g,x,x^y);}
   Stat st(g);assert(!st.full&&st.e==682);
 }
 vector<Bank>bank;vector<View>views;
 for(int c=0;c<8;c++){
   int b=1<<c;
   auto ex=[&](int x){return(x&(b-1))+((x&~(b-1))<<1);};
   auto cut=[&](int z){return(z&(b-1))+((z>>1)&~(b-1));};
   for(auto g:seeds)for(int side:{0,b}){
      Layer x;
      for(int i=0;i<128;i++)x[i]=cut(g[ex(i)|side]);
      bank.emplace_back(x);views.push_back(view(x));
   }
 }
 long nt=0,expensive=0;
 for(int j=0;j<(pilot?8:48);j++){
   auto&B=bank[j];array<int,7>p{0,1,2,3,4,5,6};long trials[48]{},checks[48]{};
   do{
     Layer h{},v;for(int x=1;x<128;x++)h[x]=h[x&(x-1)]^(1<<p[low(x)]);
     for(int x=0;x<128;x++)v[h[x]]=h[B.v[0].g[x]];
     View table[128];table[0]=view(v);
     for(int d=0;d<7;d++)table[64][d]=swapbit(table[0][d],d);
     for(int d=0;d<6;d++)for(int t=0;t<128;t++)if((t&63)<(1<<d)){
        int z=t^(1<<d)^64;
        for(int k=0;k<7;k++)table[z][k]=swapbit(table[t][k],d);
     }
     for(int i=0;i<=j;i++){
       auto&A=bank[i];int req=A.credit+B.credit+128-682;
       for(int t=0;t<128;t++){
          nt++;
          if(greedy<0,1,2,3,4,5,6>(views[i],table[t])>=req||
             greedy<6,5,4,3,2,1,0>(views[i],table[t])>=req)continue;
          expensive++;
          int r=matching(A.v[0].g,v,t,req);if(r>=req)continue;
          trials[i]++;
          for(auto&l:A.v)for(auto&y:B.v){
             int target=l.e+y.e+128-682;
             if(r>=int(target+l.used.size()+y.used.size()))continue;
             Layer m;
             for(int x=0;x<128;x++)m[h[x]^t]=h[y.g[x]];
             checks[i]++;
             if(matching(l.g,m,0,target)<target){
                 Graph ans{};
                 for(int k=0;k<128;k++){ans[k]=l.g[k];ans[k|128]=m[k];}
                 optimize(ans,128,-1);Stat win(ans);assert(win.e>=683&&!win.full);
                 save(ans,argv[2]);cout<<"FOUND\n";return 0;
             }
          }
       }
     }
   }while(next_permutation(p.begin(),p.end()));
   for(int i=0;i<=j;i++)if(trials[i])cout<<i<<" "<<j<<" "<<trials[i]<<" "<<checks[i]<<"\n";
 }
 cout<<nt<<" "<<expensive<<endl;
}

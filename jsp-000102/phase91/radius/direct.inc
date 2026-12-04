if(direct){
   int q[128],pre[129]={};
   iota(q,q+128,0);stable_sort(q,q+128,[&](int x,int y){return deg[x]>deg[y];});
   for(int i=0;i<128;i++)pre[i+1]=pre[i]+deg[q[i]];
   V X;
   auto dfs=[&](auto&&self,int at,int hit,int edges)->void{
       int left=s-X.size();
       if(!left){
          if(hit>=low && 7*s-2*edges==r)place(X,hit);
          return;
       }
       for(int j=at;j<=128-left;j++){
          if(hit+pre[j+left]-pre[j]<low)break;
          int x=q[j],h=hit+deg[x],e=edges;
          for(int y:X)if(has_single_bit(unsigned(x^y))){
              e++;
              if(links[x]&(x^y))h-=2;
              else if(deg[x]==3&&deg[y]==3)h-=1000;
          }
          if(h+3*(left-1)<low||7*s-2*e<r)continue;
          X.push_back(x);self(self,j+1,h,e);X.pop_back();
       }
   };
   dfs(dfs,0,0,0);
   continue;
}

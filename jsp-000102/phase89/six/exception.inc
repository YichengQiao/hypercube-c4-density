int power,Q=-1,niltarget;
 bool contains(int q,int e){auto& f=faces[q];return find(f.begin(),f.end(),e)!=f.end();}
 bool on(Links&l,int e,int q){
   if(!pin(l,e,0))return false;
   for(int k=0;k<8;k++)if(k!=e%8&&ix[e][k]!=q){
      bool b=num[ix[e][k]]>0;
      if(!pin(l,edge(e/8^(1<<k),e%8),b))return false;
      if(b&&(!pin(l,edge(e/8,k),1)||!pin(l,edge(endv(e),k),1)))return false;
   }
   return true;
 }
 bool degree(Links&l,int n){
    unsigned char d[256]{};
    pair<int,int> range[256];for(auto& x:range)x={n==9?5:4,6};
    for(int i=0;i<n;i++)for(int v:{a[i]/8,endv(a[i])})d[v]++;
    for(int i=0;i<n;i++)for(int v:{a[i]/8,endv(a[i])})range[v]={5-d[v],6-d[v]};
    for(int i=0;i<n;i++){
       int e=a[i],need=7+cnt[e]-(num[Q]&&contains(Q,e))-(e==niltarget);
       for(int v:{e/8,endv(e)}){
          auto&[lo,hi]=range[v];auto [l,r]=range[v^(1<<(e%8))];
          lo=max(lo,need-r);hi=min(hi,need-l);
          if(lo>hi)return false;
       }
    }
    for(int j=0;j<n+6;j++){
       int e=j<6?m[j]:a[j-6];
       for(int v:{e/8,endv(e)}){
          int yes=0,no=0,mi=0,ma=0;
          for(int i=0;i<8;i++){
              int b=l.value(v,i);yes+=b==1;no+=b==0;
              auto [x,y]=range[v^(1<<i)];x-=5;y-=5;
              mi+=b==-1?min(x,-y):b?x:-y;
              ma+=b==-1?max(y,-x):b?y:-x;
          }
          auto&[lo,hi]=range[v];
          lo=max(lo,yes);hi=min(hi,8-no);
          if(lo>hi||12-2*lo<mi||12-2*hi>ma)return false;
       }
    }
    return true;
 }
 void extend(Links&l,int n,int start){
   if(!degree(l,n))return;
   if(n==9){
    test++;int C=20;
    for(int e:m){
       int p=0;for(int k=0;k<8;k++)if(k!=e%8){
         int i=ix[e][k],pos=0;
         for(int f:faces[i])pos+=find(a.begin(),a.end(),f)!=a.end();
         if(num[i]>=2 && !pos)return;
         p+=(pos%2&&num[i]==1);
       }
       if(p<2)return;
    }
    pass++;cout<<65;for(int e:m)cout<<" "<<e;for(int e:a)cout<<" "<<e;cout<<'\n';return;
   }
   for(int i=start;i<sz;i++){
      int e=queue[i];if(del[e]||cnt[e]!=1||contains(Q,e))continue;
      if(any_of(a.begin(),a.begin()+n,[&](int f){return co(f,e);}))continue;
      Links u=l;if(!on(u,e,-1))continue;
      a[n]=e;extend(u,n+1,i+1);
   }
 }
 // Add all missing members on the unique cofacial square.
 void complete(Links&l,int n,int q,int gain,int touched){
   if(num[q]!=(gain==12))return;
   int in=0,possible=0;
   auto&f=faces[q];
   for(int k=0;k<4;k++){
      int e=f[k];if(find(a.begin(),a.begin()+n,e)!=a.begin()+n){in|=1<<k;continue;}
      if(del[e]||cnt[e]>=2)continue;
      bool allow=true;
      for(int j=0;j<n;j++)if(co(e,a[j])&&!contains(q,a[j]))allow=false;
      if(allow)possible|=1<<k;
   }
   for(int t=possible;;t=(t-1)&possible){
      int b=in|t,count=pc(b),z=0;
      if((count==2&&power>=11)||(count==3&&num[q])){
        int na=n+pc(t);
        if(na<=9){
          int j=n;
          for(int k=0;k<4;k++)if(t>>k&1){int e=f[k];a[j++]=e;z+=!cnt[e];}
          if(z==(gain==11)){
             for(int k=0;k<4;k++)if(!(b>>k&1)&&(!num[q]||del[f[k]])){
                Links u=l;bool good=true;
                for(int h=0;h<4;h++)good=good&&pin(u,f[h],k==h);
                for(int i=n;i<na;i++)good=good&&on(u,a[i],q);
                if(good){Q=q;niltarget=f[k^1];ok[na]++;extend(u,na,0);}
             }
          }
        }
      }
      if(!t)break;
   }
 }
 void end(int n,int q,int gain){
   if(gain<12&&power<11)return;
   done[n]++; Links l;
   for(int e:m)if(!pin(l,e,1))return;
   if(q>=0){
      if(num[q]!=(gain==12))return;
      for(int i=0;i<n;i++)if(!on(l,a[i],q))return;
      complete(l,n,q,gain,2);return;
   }
   if(n==9)return;
   // No two of the selected high-incidence additions share a face.
   // Skip the one which could belong to Q, or skip none.
   for(int j=0;j<n;j++){
      Links u=l;bool ok=true;
      for(int i=j+1;i<n;i++)if(!on(u,a[i],-1)){ok=false;break;}
      if(ok)for(int k=0;k<8;k++)if(k!=a[j]%8){
          int f=ix[a[j]][k];if(num[f]!=(gain==12))continue;
          Links v=u;if(on(v,a[j],f))complete(v,n,f,gain,1);
      }
      if(!on(l,a[j],-1))return;
   }
   if(n>7)return;
   // At least one of the two low-incidence additions meets a deletion.
   bool visited[1792]{};
   for(int i=0;i<sz;i++){int e=queue[i];if(del[e]||cnt[e]!=1)continue;
      for(int k=0;k<8;k++)if(k!=e%8){
        int f=ix[e][k];if(visited[f]||num[f]!=(gain==12))continue;
        visited[f]=true;bool overlap=false;
        for(int j=0;j<n;j++)overlap|=contains(f,a[j]);
        if(!overlap)complete(l,n,f,gain,0);
      }
   }
 }
 int common(int e,int f){
    int k=e%8==f%8?countr_zero(unsigned(e/8^f/8)):f%8;
    return ix[e][k];
 }
 B four;
 void dfs(B opts,B chosen,int n,int g,int q){
   int want=power<11||four&chosen?12:10;
   if(q>=0){if(num[q])want=12;else if(want==12||g>11)return;}
   if(g>=want)end(n,q,g);
   if(g==12||n==9)return;
   while(opts){
     if(g+min(9-n,pc64(opts))+min(9-n,pc64(opts&three))+min(2,pc64(opts&four))<want)return;
     int k=countr_zero(opts);opts&=opts-1;int e=cand[k];
     int gain=g+cnt[e]-1;if(gain>12)continue;
     B ff=chosen&bad[k];
     int face=q;
     if(ff){
         if(q<0)face=common(e,cand[countr_zero(ff)]);
         if(num[face]>1||!contains(face,e))continue;
         bool conflict=false;
         for(B b=ff;b;b&=b-1)if(!contains(face,cand[countr_zero(b)]))conflict=true;
         if(conflict)continue;
     }
     B allow=opts;
     if(face>=0){
        if(q<0){
            B block=bad[k];
            for(B b=chosen;b;b&=b-1)block|=bad[countr_zero(b)];
            if(num[face])for(B b=opts&block;b;b&=b-1)
                if(contains(face,cand[countr_zero(b)]))block^=b&-b;
            allow&=~block;
        }else allow&=~bad[k];
     }
     a[n]=e;dfs(allow,chosen|(1ull<<k),n+1,gain,face);
   }
 }
 int pc64(B b){return popcount(b);}
 void act(){
    nn=0;three=0;four=0;
    for(int i=0;i<sz;i++){int e=queue[i];if(!del[e]&&cnt[e]>=2&&cnt[e]<=4){
        if(cnt[e]>=3)three|=1ull<<nn;
        if(cnt[e]==4)four|=1ull<<nn;
        cand[nn++]=e;
    }}
    int goal=power>=11?10:12;
    if(min(nn,9)+pc64(three)+min(2,pc64(four))<goal)return;
    avail++;maxsize=max(maxsize,(long long)nn);
    fill(bad,bad+nn,0);
    for(int i=0;i<nn;i++)for(int j=0;j<i;j++)if(co(cand[i],cand[j])){
      bad[i]|=1ull<<j;bad[j]|=1ull<<i;
    }
    dfs((1ull<<nn)-1,0,0,0,-1);
 }

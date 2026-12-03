// Appended after gauge and physical lane routines.
int z,n,inx[128],bd[128],avail[128],extra;
long roots=0,placed=0,live=0;
bool inside[1024];
int H[14],hsize,measure;
unsigned debug=0;
void branch(__m256i v,int i,int at,int due){
   auto go=[&](int e,int next){
       int x=e/8,y=endv(e);
       if(deg[x]>=avail[x]||deg[y]>=avail[y])return;
       int c=due-loss[where[e]];
       if(c<0||c>6*(14-i))return;
       w[i]=e;
       auto a=plusv(v,e);
       if(i<14){
           flip(e,1);branch(a,i+1,next,c);flip(e,-1);return;
       }
       ++placed;
       if(_mm256_movemask_epi8(_mm256_cmpgt_epi8(bound.get(),a)))return;
       for(int f:squares[e])odd[f]^=1;
       bool ok=true;
       for(int q:w){
          bool keep=false;for(int f:squares[q])if(!odd[f]){keep=true;break;}
          if(!keep){ok=false;break;}
       }
       for(int f:squares[e])odd[f]^=1;
       if(!ok)return;
       ++live;if(!quick)inspect(w);
   };
   if(i<15-extra){
       for(int j=at;j<=hsize-15+i+extra;j++)go(H[j],i==14-extra?0:j+1);
   }else if(i==14){
       // Exterior edge never receives loss from the crossing square.
       if(!due)return;
       for(int j=at&~31;j<448;j+=32){
          auto a=_mm256_loadu_si256((__m256i*)(loss+j));
          unsigned u=_mm256_movemask_epi8(_mm256_cmpeq_epi8(a,_mm256_set1_epi8(due)));
          if(j<at)u&=~0u<<(at-j);
          for(;u;u&=u-1){
             int e=pool[j+countr_zero(u)];
             if(!inside[e])go(e,0);
          }
       }
   }else{
      assert(i==13);
      for(int j=0;j<448;j++)if(!inside[pool[j]])go(pool[j],j+1);
   }
}
int main(int argc,char**argv){
   geometry();set_up();
   z=atoi(argv[1]);m=atoi(argv[2]);n=15-z-m;
   need=3*n-atoi(argv[3])/2;quick=argc>4;
   for(int i=0;i<8;i++)bound.x[i]=7;
   Shape B(m);
   while(cin>>B[0]){
       for(int j=1;j<m;j++)cin>>B[j];
       __m256i v=_mm256_setzero_si256();
       for(int i=0;i<m;i++){
          int e=B[i];used[e]=1;w[i]=e+1024;v=plusv(v,w[i]);flip(w[i],1);
       }
       Shape sites;
       for(int x=0;x<128;x++){
          int k=deg[128+x];bd[x]=k;
          avail[x]=n==5||k==4?3:4;
          if(k<=2 && k>=7-n)sites.push_back(x);
       }
       auto visit=[&](const Shape&S){
           for(int x:S)inx[x]=1;
           int t=0,hits=0;
           for(int x:S)for(int y:S)t+=x<y&&pc(x^y)==1;
           for(int e:B)hits+=inx[e/8]!=inx[endv(e)];
           extra=n-4-3*z+t+hits;
           if(extra>=0&&m-4-z+t>=0){
                hsize=0;
                for(int e:B)if(inx[e/8]==inx[endv(e)])H[hsize++]=e;
                int a=m;auto u=v;
                for(int x:S){
                    int f=w[a++]=8*x+7;u=plusv(u,f);
                    // Only horizontal degree and horizontal losses tracked.
                    for(int g:squares[f])odd[g]^=1;
                    avail[x]=2;
                    for(int j=0;j<7;j++){
                       int e=edge(x,j);
                       if(!inx[x^(1<<j)]&&!used[e])H[hsize++]=e;
                    }
                }
                assert(hsize==7+n-2*extra && hsize<=14 && extra<=2);
                for(int j=0;j<hsize;j++)inside[H[j]]=true;
                ++roots;branch(u,m+z,0,need);
                for(int j=0;j<hsize;j++)inside[H[j]]=false;
                for(int x:S){
                    avail[x]=n==5?3:4;
                    for(int g:squares[8*x+7])odd[g]^=1;
                }
           }
           for(int x:S)inx[x]=0;
       };
       for(int x:sites){
           if(z==1)visit({x});
           if(z>=2)for(int y:sites)if(y>x){
               if(z==2)visit({x,y});
               if(z==3)for(int u:sites)if(u>y)visit({x,y,u});
           }
       }
       for(int e:B){used[e]=0;flip(e+1024,-1);}
   }
   cerr<<roots<<" "<<placed<<" "<<live<<" "<<G<<" "<<signatures.size()<<endl;
}

   if(!ok)continue;
   int E[6]={};
   int left=pc(touched[m]&par[m])-1-3*r,h=22-3*r;
   int all=32767^m;
   for(int z=all;z;z&=z-1){
     int i=countr_zero((unsigned)z);
     int x=s[i]/8,y=endv(s[i]);if(pc(x)&1)swap(x,y);
     int u=pc(at[x]&all),v=pc(at[y]&all);assert(u<=4&&v<=4);
     int b=pc(touched[m]&par[m]&ray[i]); 
     for(int j=0;j<6;j++)E[j]+=total[u][v][b][j];
   }
   for(int j=0;j<6;j++)if(E[j]>12*(h*(rates[j][0]+rates[j][1])+left*rates[j][2]))ok=false;
   if(!ok)continue;

++counted[0];
   int candidate=touched[m]&par[m];
   int solo=candidate;
   for(int bits=candidate & multi;bits;bits&=bits-1){
      int k=countr_zero((unsigned)bits);
      if(pc(fs[k]&all)!=1)solo^=1<<k;
   }
   fill(E,E+6,0);
   for(int z=all;z;z&=z-1){
     int i=countr_zero((unsigned)z);
     int x=s[i]/8,y=endv(s[i]);if(pc(x)&1)swap(x,y);
     int u=pc(at[x]&all),v=pc(at[y]&all);
     int b=pc(solo&ray[i]);
     for(int j=0;j<6;j++)E[j]+=fine[u][v][b][j];
   }
   for(int j=0;j<6;j++)if(E[j]>12*(h*(rates[j][0]+rates[j][1])+left*rates[j][2]))ok=false;
   if(!ok)continue;
   ++counted[1];

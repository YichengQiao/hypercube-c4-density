int fine[5][5][8][6],first[5][5][8][6][9],last[5][5][8][6][9];
void initfine(){
 auto q=[](int d){return (d-5)*(d-6)/2;};
 for(int x=1;x<=4;x++) for(int y=1;y<=4;y++) for(int b=0;b<=7;b++){
   for(int j=0;j<6;j++){
     int best=100000;
     auto f=first[x][y][b][j],l=last[x][y][b][j];
     fill(f,f+9,best);fill(l,l+9,best);
     int t=rates[j][2];
     for(int u=0;u<=8-x;u++) for(int v=0;v<=8-y;v++) if(u+v<=7+b){
       int z=max({0,b-u,b-v,9+b-u-v-x-y});
       int c=12*t*z+12/x*(rates[j][0]*q(u)+t*q(u+x))
                            +12/y*(rates[j][1]*q(v)+t*q(v+y));
       best=min(best,c);f[u]=min(f[u],c);l[v]=min(l[v],c);
     }
     fine[x][y][b][j]=best;
   }
 }
}

int total[5][5][8][6];
const int rates[6][3]={{1,1,0},{1,1,1},{1,1,2},{0,1,2},{1,0,2},{0,0,1}};
void initcost(){
 auto q=[](int d){return (d-5)*(d-6)/2;};
 for(int x=1;x<=4;x++)for(int y=1;y<=4;y++)for(int b=0;b<=7;b++)
 for(int j=0;j<6;j++){
    int best=100000;
    for(int u=0;u<=8-x;u++)for(int v=0;v<=8-y;v++)if(u+v<=7+b)
      best=min(best,12/x*(rates[j][0]*q(u)+rates[j][2]*q(u+x))
                   +12/y*(rates[j][1]*q(v)+rates[j][2]*q(v+y)));
    total[x][y][b][j]=best;
 }
}

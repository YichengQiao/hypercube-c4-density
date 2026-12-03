int main(int argc,char**argv){
 split_depth=stoi(argv[1]);
 long trials=0,leaves=0,live=0;array<int,15> v;
 int id,m,x,j;
 while(cin>>id>>m>>x>>j){
  for(int i=0;i<14;i++)cin>>v[i];
  int y=x^(1<<j);v[14]=8*min(x,y)+j;Case c(v); c.X=x;c.Y=y;c.axis=j;
  for(int d=2;d<=3;d++){
    c.dx=d;trials++;c.prep(m);
    if(c.solve()){live++;cout<<id<<" "<<m<<" "<<x<<" "<<j<<" "<<d<<endl;}
    leaves+=c.leaf;
  }
 }
 cerr<<trials<<" "<<leaves<<" "<<live<<endl;
}

int main(int argc,char**argv){
 split_depth=stoi(argv[1]);
 long trials=0,leaves=0,live=0;array<int,15> v;
 int id,k;
 while(cin>>id>>k){
  for(int i=0;i<14;i++)cin>>v[i];
  vector<int> masks(k);for(int&m:masks)cin>>m;
  bool used[256]={};int avoid[256]={},reach[256]={};
  for(int i=0;i<14;i++)for(int x:{v[i]/8,v[i]/8^(1<<(v[i]%8))}){
   used[x]=true;for(int d=0;d<8;d++){int y=x^(1<<d);
    reach[y]|=1<<i;avoid[y]|=1<<(v[i]%8);}
  }
  for(int x=0;x<256;x++)if(!used[x]&&pc(reach[x])>=2)
   for(int j=0;j<8;j++){
    int y=x^(1<<j);if(used[y]||avoid[x]>>j&1)continue;
    v[14]=8*min(x,y)+j;Case c(v);c.X=x;
    for(int m:masks){
     int z=pc(reach[x]&~m);if(z<2)continue;
     trials++; c.prep(m);c.minX=z<4?3:2;
     if(c.solve()){live++;cout<<id<<" "<<m<<" "<<x<<" "<<j<<endl;}
     leaves+=c.leaf;
    }
   }
 }
 cerr<<trials<<" "<<leaves<<" "<<live<<endl;
}

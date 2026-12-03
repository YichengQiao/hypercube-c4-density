#define main original
#include "core.cpp"
#undef main
int main(int argc,char**argv){
  int n=0;W hw;long total=0;
  while(cin>>hw){
    G mat[2],layers[2]={};V v;
    for(auto &g:mat)for(auto &u:g)cin>>u;
    for(auto &u:v)cin>>u;assert(v[5]==37&&cin);
    for(int i=0;i<2;i++){
       for(int d=0;d<5;d++)
           layers[i][d]=((mat[0][d]>>(16*i))&65535) | ((mat[1][d]>>(16*i))<<16);
       layers[i][5]=~(hw>>(32*i));
    }
    Runner r(base.push(layers[0]),base.push(layers[1]));
    assert(r.holes==hw);
    for(int i=0;i<2;i++)for(int d=0;d<5;d++)assert(r.mat[i][d]==mat[i][d]);
    r.minimum=atoi(argv[1]);r.out=&cout;r.dfs(~0ull,0);
    assert(r.emit>0);total+=r.emit;n++;
  }
  cerr<<n<<" "<<total<<"\n";
}

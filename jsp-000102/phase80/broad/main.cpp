bool shortcut(array<int,15>w){
 int d[256]={};bool sw[2048]={};
 for(int i=0;i<N;i++){
  int e=w[i];sw[e]=1;d[e/8]++;d[(e/8)^(1<<(e%8))]++;
 }
 vector<int> v;for(int i=0;i<256;i++)if(d[i]>=2)v.push_back(i);
 auto fee=[&](int x,int y){
  int z=x^y;
  if(pc(z)!=1)return 0;
  return 2*int(sw[8*min(x,y)+countr_zero(unsigned(z))])-1;
 };
 int n=v.size();
 for(int a=0;a<n;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
  int x=v[a],y=v[b],z=v[c];
  int f=12-d[x]-d[y]-d[z]+fee(x,y)+fee(z,y)+fee(x,z);
  if(f<0)return true;
  for(int i=0;i<c;i++)if(f+4-d[v[i]]+fee(v[i],x)+fee(v[i],y)+fee(v[i],z)<0)return true;
 }
 return false;
}
int main(int argc,char**argv){
 N=stoi(argv[1]);split_depth=stoi(argv[2]);
 int n=0,nn=0,comp=0;
 long long count=0,states=0,leaves=0,live=0;
 array<int,15>w{};
 while(cin>>w[0]){
  for(int i=1;i<N;i++)cin>>w[i];
  n++;
  if(shortcut(w))continue;
  Case obj(w);if(!obj.valid)continue;
  nn++;
  vector<int> ff;for(auto&f:obj.faces)if(pc(f.lift)>=2)ff.push_back(f.lift);
  bool alive=false;
  for(T=0;2*T<15-N;T++)for(int m=0;m<1<<N;m++){
   int r=pc(m)+T;if(r<5||r>6||N<=2*pc(m))continue;
   int poss=T*(15-N-T);
   for(int w:ff)poss+=(w&m)&&pc(w&~m)%2;
   if(poss<1+3*r+(N==14))continue;
   count++;
   if(split_depth<0)continue;
   assert(obj.prep(m)>=0);
   if(obj.solve()){cout<<n<<" "<<T<<" "<<m<<endl; live++;alive=1;}
   leaves+=obj.leaf;
  }
  comp+=alive;
 }
 cerr<<N<<" "<<n<<" "<<nn<<" "<<count<<" "<<leaves<<" "<<live<<" "<<comp<<endl;
}

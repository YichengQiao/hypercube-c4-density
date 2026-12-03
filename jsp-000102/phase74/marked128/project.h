using namespace std;
using Q=array<int,5>;
struct Arm{Q quota;M size;array<long,4>weight;};
map<M,vector<Arm>> low,high;
void readArm(map<M,vector<Arm>>& g){
  int n;cin>>n;while(n--){Arm a;M h;cin>>h>>a.size;for(auto&i:a.quota)cin>>i;for(auto&i:a.weight)cin>>i;g[h].push_back(a);}assert(cin);
}
struct Rate{
  int u[6];int lim[64];
  M a[6],b[6];
  Rate(W s){
     fill(lim,lim+64,1000);
     for(int j=0;j<6;j++){
      a[j]=_pext_u64(s,sub[j][0]);b[j]=_pext_u64(s,sub[j][1]);
      auto&c=table(a[j]);auto&d=table(b[j]);
      int u0=popcount(a[j]),u1=popcount(b[j]);u[j]=246-bound[u0]-bound[u1];
      for(int m=0;m<32;m++){int t=_pdep_u32(m,63^(1<<j));lim[t]=min(lim[t],c[m]+d[m]);}
     }
  }
  int ok(Q p,bool full){
    int a0[6];copy(p.begin(),p.end(),a0);a0[5]=37;
    for(int i=0;i<6;i++)if(a0[i]<u[i])return 0;
    int req[63]={};for(int m=1;m<63;m++){
        int d=countr_zero((M)m);req[m]=req[m^(1<<d)]+a0[d];if(req[m]>lim[m])return 1;
    }
    if(!full)return 2;
    for(int i=0;i<5;i++){
       Q goal;for(int j=0,k=0;j<6;j++)if(i!=j)goal[k++]=a0[j];
       Split s{a[i],b[i],table(a[i]),table(b[i]),goal};
       if(!s.allowed())return 2;
    }
    return 3;
  }
};
int main(int ac,char**av){
 assert(load()==0);int n;cin>>n;set<Q> ok;
 while(n--){Q s;for(auto&u:s)cin>>u;ok.insert(s);}
 readArm(low);readArm(high);int id=0;
 map<Q,array<array<long,5>,4>>totals;
 for(auto&[m,a]:low){
   if(id++%atoi(av[1]))continue;
   cache.clear();
   for(auto &[t,b]:high){
      Rate rates((W(t)<<32)|m);
      for(auto&l:a)for(auto&r:b){
        Q p;for(int j=0;j<5;j++)p[j]=l.quota[j]+r.quota[j];auto z=p;sort(z.begin(),z.end());
        if(!ok.count(z))continue;
        auto &v=totals[z];int s=rates.ok(p,atoi(av[2]));
        for(int k=0;k<=s;k++){
           v[k][0]++;
           for(int c=0;c<4;c++)v[k][c+1]+=l.weight[c]*r.size*l.size;
        }
      }
   }
 }
 for(auto [q,v]:totals){
   for(auto k:q)cout<<k<<" ";for(auto a:v)for(auto k:a)cout<<k<<" ";cout<<endl;
 }
}

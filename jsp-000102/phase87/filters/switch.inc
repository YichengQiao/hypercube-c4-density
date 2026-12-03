// Given the roles on the complementary four slots, recheck the old roles.
bool supports(State &A, Role m, State&B,Role n,int star,int x){
   auto pc=[](int z){return popcount(unsigned(z));};
   auto charge=[](int d){return (d-5)*(d-6)/2;};
   int k=n.mask&star, d=4+pc(m.mask&star)-pc(k),r=pc(m.mask);
   if(charge(d)>22-3*r)return false;
   // Spokes deleted in the second word are absent even from the first union.
   int can=m.cand;unsigned S=0;
   for(int t=k;t;t&=t-1){
       int j=countr_zero(unsigned(t)),e=B.s[j];
       S|=1<<e%8;
       can&=~A.moved[j];
   }
   if(pc(can)<1+3*r+charge(8-pc(k)))return false;
   for(int a=m.mask;a;a&=a-1) {
       int j=countr_zero(unsigned(a));
       if(pc(can&m.priv&A.ray[j])<2)return false;
       // Each of exactly five deletions must privately cover an empty square.
       if(r==5&&(star>>j&1)&&!(S&A.single[j]))return false;
   }
   // Tighten the price after deleting impossible candidates. The site
   // charge is counted via its additions, or explicitly when it has none.
   int E[6]={};int all=32767^m.mask;
   if(!(all&star))
      for(int j=0;j<6;j++)E[j]=12*charge(d)*(rates[j][pc(x)&1]+rates[j][2]);
   for(int z=all;z;z&=z-1){
      int i=countr_zero((unsigned)z);
      int a=A.s[i]/8,b=endv(A.s[i]);if(pc(a)&1)swap(a,b);
      int u=pc(A.at[a]&all),v=pc(A.at[b]&all);
      int t=pc(can&m.solo&A.ray[i]);
      for(int j=0;j<6;j++)E[j]+=x==a?first[u][v][t][j][d]:
        x==b?last[u][v][t][j][d]:fine[u][v][t][j];
   }
   int h=22-3*r,left=pc(can)-1-3*r;
   for(int j=0;j<6;j++)
       if(E[j]>12*(h*(rates[j][0]+rates[j][1])+left*rates[j][2]))return false;
   return true;
}
void moves(State&A,State&B,int star){
   for(int i=0;i<15;i++)if(star>>i&1){
       A.moved[i]=0;
       for(int f:squares[B.s[i]])if(A.fid[f])A.moved[i]|=1<<(A.fid[f]-1);
   }
}
int main(int argc,char**){initcost();initfine();geometry();
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int row=0;
 Shape s(15);
 while(cin>>s[0]){
    for(int i=1;i<15;i++)cin>>s[i];
    State a(s);auto initial=a.kept;
    for(int x=0;x<256;x++){
        int star=a.at[x];
        if(popcount(unsigned(star))!=4||a.kept.empty())continue;
        Shape t=s;int d=0;
        for(int j=0;j<15;j++)if(star>>j&1){
            while(find(s.begin(),s.end(),edge(x,d))!=s.end())d++;
            assert(d<8);
            t[j]=edge(x,d++);
        }
        State b(t);moves(a,b,star);moves(b,a,star);
        vector<Role> ok;
        for(auto m:a.kept)for(auto n:b.kept){
            if((m.mask^n.mask)&~star)continue;
            if(!supports(a,m,b,n,star,x)||!supports(b,n,a,m,star,x))continue;
            ok.push_back(m);break;
        }
        a.kept=move(ok);
    }
    if(argc==1)cout<<a.counted[0]<<" "<<initial.size()<<" "<<a.kept.size()<<"\n";
    else if(!a.kept.empty()){
       cout<<row<<" "<<a.kept.size();
       for(int e:s)cout<<" "<<e;
       for(auto& m:a.kept)cout<<" "<<m.mask;
       cout<<"\n";
    }
    ++row;
 }
}

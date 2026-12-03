if(gap==1){
 const int x[4]={0,2,0,1},y[4]={1,3,2,3};
 for(auto &row:bank)for(auto&v:row)
    sort(v.begin(),v.end(),[](auto&a,auto&b){return tie(a.score,a.g)<tie(b.score,b.g);});
 map<array<int,4>,int> cost;
 auto lower=[&](int j,int l,int m,int lo,int threshold,int base){
    int &z=cost[{j,l,m,lo}];
    if(z<0)return -z;
    z=max(z,base);
    auto &a=bank[x[j]][l],&b=bank[y[j]][m];
    int trials=0;
    for(;z<=threshold;z++){
       if(b.empty())continue;
       for(auto&u:a){
          if(u.score+b.front().score>z)break;
          for(auto&v:b){
             if(u.score+v.score>z)break;
             if(++trials>15000){z=-z;return -z;}
             unsigned ban=u.score+v.score==z?link[j]&u.force&v.force:0;
             if(greedy(u.g,v.g,ban)<lo)continue;
             Graph g=u.g;
             for(int h=0;h<16;h++)g[h]&=(ban>>h&1)?0:~(ban>>16);
             if(bound(g,v.g)-popcount(ban)<lo)continue;
             z=-z;return -z;
          }
       }
    }
    return z;
 };
 for(auto&row:cap)for(int j=0;j<nb;j++)if(eps[j]==1)row[j]=0;
 int hit=0,dropped=0;
 for(auto&t:r){
    int slack=43-accumulate(t.L,t.L+4,0);
    for(int j=0;j<4;j++){
        int a=x[j],b=y[j],l=t.n[a],m=t.n[b];
        if(eps[l]||eps[m])continue;
        int base=t.L[a]+t.L[b], limit=base+slack, quota=j<2?38:40;
        t.pay[j]=lower(j,l,m,quota-t.C[j^1],limit,base);
        if(t.pay[j]>base)hit++;
        // Every completion must meet quota - max(other), even when
        // the opposite link itself cannot reach that maximum.
    }
    bool dead=false;
    for(int j=0;j<4;j++){
       t.ub[j]=slack+t.L[j];
       for(int k=0;k<4;k++)if(j!=x[k]&&j!=y[k])
           t.ub[j]=min(t.ub[j],43-t.pay[k]-t.L[j^x[k]^y[k]]);
       if(t.ub[j]<t.L[j])dead=true;
    }
    if(dead){dropped++;fill(t.ub,t.ub+4,-1);continue;}
    for(int j=0;j<4;j++)if(eps[t.n[j]]==1)
       cap[j][t.n[j]]=max(cap[j][t.n[j]],t.ub[j]);
 }
 cerr<<"tightprices "<<cost.size()<<" "<<hit<<" "<<dropped<<endl;
}

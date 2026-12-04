// Capacity two per site, one per distinguished (diagonal) edge.
int pack2(Graph a) {
    int z[16][16]{}, deg[16]{},total=0;
    for(int x=0;x<16;x++) for(int k=0;k<2;k++){
        int seen=0;
        auto augment=[&](auto&self,int i)->bool {
            for(U u=a[i];u;u&=u-1){
                int j=countr_zero(u);
                if(seen>>j&1 || z[i][j]==2-(i==j))continue;
                seen|=1<<j;
                if(deg[j]<2){deg[j]++;z[i][j]++;return true;}
                for(int s=0;s<16;s++)if(z[s][j]>0&&self(self,s)){
                    z[s][j]--;z[i][j]++;return true;
                }
            }
            return false;
        };
        if(augment(augment,x))total++; else break;
    }
    int sum=0;
    for(int i=0;i<16;i++){
        int l=0,r=0;
        for(int j=0;j<16;j++){
            l+=z[i][j];r+=z[j][i];
            assert(0<=z[i][j]&&z[i][j]<= ((a[i]>>j&1)?2-(i==j):0));
        }
        assert(l<=2&&r<=2);sum+=l;
    }
    assert(sum==total);
    return total;
}
long entered=0,horizontal=0,packed=0;
unordered_map<const Pl*,pair<int,int>>lower_cache;
bool discard(array<const Pl*,4> const&c, Graph *b,int slack){
    if(slack>1)return false;
    ++entered;int alone=0,with=0;
    if(lower_cache.size()>300000)lower_cache.clear();
    for(int j=0;j<4;j++){
        auto x=c[j];
        auto it=lower_cache.find(x);
        if(it==lower_cache.end()){
            Graph a=x->g;
            for(int i=0;i<16;i++)a[i]&=b[j][i];
            int n=pack2(a);
            for(int i=0;i<16;i++)a[i]&=~(1u<<i);
            int h=32-bound(a,a);
            assert(2*h<=n && n<=2*x->score);
            it=lower_cache.emplace(x,make_pair(h,n)).first;
        }
        alone+=it->second.first;with+=it->second.second;
    }
    if(alone>43){horizontal++;return true;}
    if(with>88){packed++;return true;}
    return false;
}

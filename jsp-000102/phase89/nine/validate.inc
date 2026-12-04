// Independently form the entire transported word on sparse slots.
long copies=0,switched=0;
void testcopy(const int* w,int i,int h,int x,int left,int a,int n,int misses){
    int u=1<<i; array<bool,16384> f{};
    array<bool,2048> t{};
    for(int k=0;k<15;k++){
        int e=w[k];
        for(int b:squares[e]) f[b]^=1;
        if(e%8!=i && bool((e/8)&u)==h)t[e]=true;
    }
    if(x>=0){
        for(int j=0;j<8;j++)if(j!=i)t[edge(x,j)]^=1;
        switched++;
    }else copies++;
    int count[2]={},weight[2]={};
    for(int e:all_edges)if(e%8!=i&&bool((e/8)&u)==h){
        for(int b:squares[e])if(b/2048==i||b/256%8==i)t[e^(8*u)]=t[e]^f[b];
    }
    for(int b=0;b<16384;b++)
        if(f[b]&&b/2048!=i&&b/256%8!=i)weight[bool(b&u)]++;
    for(int e:all_edges)if(t[e]){
        assert(e%8!=i);
        count[bool((e/8)&u)]++;
        for(int b:squares[e])f[b]^=1;
    }
    assert(!any_of(f.begin(),f.end(),[](bool b){return b;}));
    int j=count[0]>count[1],length=count[0]+count[1];
    assert(count[h]==n&&length==9+2*misses);
    assert(length<15||(length==15&&make_pair(count[j],weight[j])<make_pair(left,a)));
}

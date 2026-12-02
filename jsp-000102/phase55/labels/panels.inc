struct SqPair { unsigned horizontal[2], vertical[2]; };
    vector<SqPair> tests; vector<int> reindex;
    for(int i=0;i<4;i++)for(int v=0;v<16;v++)if(!(v&(1<<i)))reindex.push_back(ix4[v][v^(1<<i)]);
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        int inside=(1<<i)|(1<<j),outside=15^inside;
        for(int v=0;v<16;v++)if(!(v&inside)&&v<(v^outside)){
            SqPair test{};
            for(int k=0;k<2;k++){
                int x=k?(v^outside):v,a=x^(1<<i),b=x^(1<<j),c=a^(1<<j);
                test.horizontal[k]=(1u<<ix4[x][a])|(1u<<ix4[b][c]);
                test.vertical[k]=(1u<<ix4[x][b])|(1u<<ix4[a][c]);
            }tests.push_back(test);
        }
    }
    assert(tests.size()==12);
    struct Top{bool seen=false;I maxnum=0;unsigned mask=0;};Top tops[33][13];
// SPLIT
        int conflicts=0;
        for(auto &test:tests){
            int mark[2]={};
            for(int k=0;k<2;k++){
                unsigned dh=test.horizontal[k]&~mask,dv=test.vertical[k]&~mask;
                if(dh&&(dh&(dh-1))==0&&!dv)mark[k]=1;
                if(dv&&(dv&(dv-1))==0&&!dh)mark[k]=2;
            }
            conflicts+=mark[0]*mark[1]==2;
        }
        auto &top=tops[popcount(mask)][conflicts];
        if(!top.seen||numerator>top.maxnum)top={true,numerator,mask};
// SPLIT
    for(int e=0;e<=32;e++)for(int b=0;b<=12;b++)if(tops[e][b].seen){
        auto &t=tops[e][b];unsigned physical=0;
        for(int i=0;i<32;i++)physical|=((t.mask>>reindex[i])&1u)<<i;
        cerr<<e<<" "<<b<<" "<<dec(t.maxnum)<<" "<<physical<<"\n";
    }

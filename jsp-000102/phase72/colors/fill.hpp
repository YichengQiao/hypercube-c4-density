// Added methods of Run. A color variable is true in x iff its component
// retains the reference layer. Exchanging both sheets fixes component zero.
    W holes=0;
    struct Choices{vector<Face> any;};
    vector<Choices> blocks;
    long emitted=0;
    void init() {
        for(int i=0;i<192;i++){
            if(c[i]==2)continue;
            if(c[i]==1&&!(holes>>tail[i]&1)&&!(holes>>(tail[i]^(1<<axis[i]))&1))continue;
            // To be maximal, on each layer either i is selected or one of
            // the five squares through i already has its three mates.
            for(int b=0;b<=1;b++){
                Choices choices;
                auto offer=[&](vector<int> q){
                    W yes=0,no=0;
                    for(int k:q){
                        if(c[k]==0)return;
                        if(c[k]==2)continue;
                        W m=1ull<<rootId[root(k)];
                        if(ref[k]==1-b)yes|=m;
                        else no|=m;
                    }
                    if(!(yes&no))choices.any.push_back({yes,no});
                };
                offer({i});
                int x=tail[i],y=x^(1<<axis[i]);
                for(int d=0;d<6;d++)if(d!=axis[i])
                    offer({pos[x][d],pos[y][d],pos[x^(1<<d)][axis[i]]});
                bool sure=false;
                for(auto [yes,no]:choices.any)if(!yes&&!no)sure=true;
                if(!sure)blocks.push_back(choices);
            }
        }
    }
    bool possible(W x,W y)const{
        for(auto &v:blocks){
            bool found=false;
            for(auto [yes,no]:v.any)if(!(no&x)&&!(yes&y)){found=true;break;}
            if(!found)return false;
        }
        return true;
    }
    void line(W x){
        emitted++;
        if(!save)return;
        unsigned g[2][6]={};int n[6]={};
        for(int i=0;i<192;i++){
            int k=axis[i],v=tail[i],slot=v%(1<<k)+((v>>(k+1))<<k);
            n[k]+=c[i];
            if(c[i]==2){g[0][k]|=1u<<slot;g[1][k]|=1u<<slot;}
            else if(c[i]==1){int layer=ref[i]^int(x>>rootId[root(i)]&1);
                g[layer][k]|=1u<<slot;}
        }
        save<<holes;
        for(auto &a:g)for(auto v:a)save<<' '<<v;
        for(auto v:n)save<<' '<<v;
        save<<'\n';
    }

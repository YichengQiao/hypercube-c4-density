assert(n==27||n==28);fits++;
    memset(match,-1,sizeof(match));
    unsigned flags=0;
    for(unsigned m=~free;m;m&=m-1){
        int k=countr_zero(m),i=link[k];assert(match[i]<0 && (x[i]>>k&1));
        match[i]=k;flags|=1u<<i;
    }
    // Encode a 28-vertex cover by its one exceptional object (if any).
    // Extra may be an unmatched vertex or a matched pair wholly in the cover.
    vector<pair<int,int>> both{{-1,-1}};
    if(n==27){
        for(int i=0;i<32;i++)both.emplace_back(i,match[i]);
        for(unsigned k=free;k;k&=k-1)both.emplace_back(-1,countr_zero(k));
    }
    for(auto [u,w]:both){
        W covered=0;unsigned fflags=flags;
        if(u>=0){covered|=1ull<<val(u,1);fflags&=~(1u<<u);}
        if(w>=0)covered|=1ull<<val(w,0);
        unsigned pos=0,neg=0;unsigned on[32]={},off[32]={};
        for(int i=0;i<32;i++)if(i!=u)for(unsigned v=x[i];v;v&=v-1){
            int k=countr_zero(v);
            if(k==w)continue;
            if(free>>k&1)pos|=1u<<i;
            else if(match[i]<0)neg|=1u<<link[k];
            else on[link[k]]|=1u<<i;
        }
        for(int j=0;j<32;j++)for(int i=0;i<32;i++)if(on[i]>>j&1)on[i]|=on[j];
        for(int j=0;j<32;j++)for(int i=0;i<32;i++)if(on[i]>>j&1)off[j]|=1u<<i;
        for(int i=0;i<32;i++){
            if(pos>>i&1)pos|=on[i];
            if(neg>>i&1)neg|=off[i];
        }
        assert(!((pos|neg)&~fflags));
        auto branch=[&](auto&&self,unsigned t,unsigned f)->void{
            if(t&f)return;
            unsigned v=fflags&~(t|f);
            if(v){int i=countr_zero(v);self(self,t|on[i],f);self(self,t,f|off[i]);return;}
            W Z=~covered;
            for(unsigned q=t;q;q&=q-1)Z^=1ull<<val(countr_zero(q),1);
            for(unsigned q=f;q;q&=q-1)Z^=1ull<<val(match[countr_zero(q)],0);
            assert(popcount(Z)==36||popcount(Z)==37);
            W dominates=Z;
            for(int i=0;i<32;i++)for(unsigned r=x[i];r;r&=r-1){
                auto v=1ull<<val(i,1),w=1ull<<val(countr_zero(r),0);
                assert(!(Z&v)||!(Z&w));
                if(Z&v)dominates|=w;
                if(Z&w)dominates|=v;
            }
            if(popcount(Z)==36)exact36++;
            if(dominates!=~0ull)return;
            sels++;actual.emplace(a,canonical(aut,b,Z));
        };
        branch(branch,pos,neg);
    }

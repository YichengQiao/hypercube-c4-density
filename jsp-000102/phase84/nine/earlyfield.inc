        int y[256],n[256],hu=0,hh[2]={},lim=22-3*r;
        for(int x:site){
            int p=0,q=0;
            for(int i=0;i<8;i++){
               int w=l.value(x,i);
               p|=(w==1)<<i;q|=(w==0)<<i;
            }
            y[x]=p;n[x]=q;
            hu+=lowq(pc(p)+plus[x],8-pc(q)+plus[x]);
            hh[pc(x)%2]+=lowq(pc(p),8-pc(q));
            if(hu>left||max(hh[0],hh[1])>lim)return false;
        }
        for(int j=0;j<15;j++)if(!(mask>>j&1)){
            int a=sw[j]/8,d=sw[j]%8,b=a^(1<<d);
            if(pc(y[a]&y[b])!=block[j]||pc(n[a]|n[b])+block[j]>8)return false;
            // All allowed simultaneous selected source arms have been pinned.
            n[b]|=y[a]&~y[b];n[a]|=y[b]&~y[a];
        }
        hu=hh[0]=hh[1]=0;
        for(int x:site){
            hu+=lowq(pc(y[x])+plus[x],8-pc(n[x])+plus[x]);
            hh[pc(x)%2]+=lowq(pc(y[x]),8-pc(n[x]));
            if(hu>left||max(hh[0],hh[1])>lim)return false;
        }

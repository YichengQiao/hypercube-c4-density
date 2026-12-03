// Only gap-2 bank prices change. For each row the three other chambers
 // make a path. For a fixed midpoint, optimize each neighbor separately.
 if(gap==2){
    int changes=0,dropped=0,done=0;long steps=0;
    for(auto&row:bank)for(auto&v:row)
       sort(v.begin(),v.end(),[](auto&x,auto&y){return tie(x.score,x.g)<tie(y.score,y.g);});
    for(auto&row:cap)for(int j=0;j<nb;j++)if(eps[j]==2)row[j]=0;
    for(auto&t:r){
       int d=-1;
       for(int z=0;z<4;z++)if(eps[t.n[z]]==2)d=z;
       if(d<0)continue;
       int o=d^3,maxscore=0, initial=43-t.L[o]-t.L[o^1]-t.L[o^2];long tried=0;
       for(auto &u:bank[o][t.n[o]]){
         if(43-u.score-t.L[o^1]-t.L[o^2]<=maxscore)break;
         int total=u.score;bool strict=false;
         for(int a:{1,2}){
             int k=o^a,j=(a==1?o>>1:2+(o&1));
             int lo=(a==1?38:40)-t.C[j^1];
             int price=99;bool exposed=false;
             for(auto &v:bank[k][t.n[k]]){
                 if(v.score>price)break;
                 if(++tried>30000)break;
                 if(greedy(u.g,v.g,0)<lo||bound(u.g,v.g)<lo)continue;
                 price=v.score;
                 U ban=link[j]&u.force&v.force;
                 if(!ban){exposed=true;break;}
                 if(greedy(u.g,v.g,ban)<lo)continue;
                 gr[0]=u.g;gr[1]=v.g;
                 if(Link(0,1).match(ban).cap>=lo){exposed=true;break;}
             }
             total+=price;
             strict|=!exposed;
             if(total>43||tried>30000)break;
         }
         if(tried>30000){maxscore=initial;break;}
         maxscore=max(maxscore,43-total-int(strict));
       }
       assert(maxscore<=initial);
       t.hi=maxscore;
       if(t.hi>=t.L[d])cap[d][t.n[d]]=max(cap[d][t.n[d]],t.hi);else ++dropped;
       changes+=maxscore<initial;steps+=tried;done+=tried<=30000;
    }
    cerr<<"path "<<done<<" "<<changes<<" "<<dropped<<" "<<steps<<endl;
 }

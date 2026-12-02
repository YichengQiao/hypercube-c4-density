// Remove edges to create empty squares, then regrow to the physical A counts.
#define main balanced_entry
#include "balanced.cpp"
#undef main
struct Growth {
    mt19937 rnd;Graph source,best,partial;int record=999,peak=0,peakF=999,legal683=0;
    int target[8]{};array<Graph,24> pool;int pooled=0;
    Growth(unsigned seed,Graph g):rnd(seed),source(g),best(g),partial(g){
        for(int e=0;e<1024;e++)target[edgeA[e]]+=g[e];
    }
    void trial(int trial){
        bool reuse=peak>0&&trial%9!=0;
        bool diversify=reuse&&pooled&&rnd()%4;
        State s(diversify?pool[rnd()%pooled]:reuse?partial:source);
        int D[8];copy(begin(target),end(target),D);
        for(int k=0;k<1024;k++)D[edgeA[k]]-=s.g[k];
        int depth=reuse?1+rnd()%(trial%7?6:16):12+rnd()%33, goal=reuse?9:9+(rnd()%4);
        for(int step=0;step<depth||s.ex||s.sx||s.h[0]<goal;step++){
            if(step>=58)return;
            int choice=-1;
            if(s.h[0]<goal && s.h[1]){
                int q;do{q=rnd()%1792;}while(s.occ[q]!=1);
                for(int e:faces[q].ed)if(s.g[e])choice=e;
            }else if((s.sx||s.ex)&&rnd()%100<60){
                // Choose a selected edge with the largest relief among a random batch.
                int best=-1;
                for(int t=0;t<24;t++){
                    int e;do{e=rnd()%1024;}while(!s.g[e]);
                    int before=s.sx+10*s.ex;s.edge(e);int gain=before-s.sx-10*s.ex;s.edge(e);
                    if(gain>best){best=gain;choice=e;}
                }
            }else{do{choice=rnd()%1024;}while(!s.g[choice]);}
            if(choice<0)return;s.edge(choice);D[edgeA[choice]]++;
        }
        int freez=rnd()%2,noise=18+rnd()%120,shadow=1+rnd()%8;
        int appended=0,n=683;for(int x:D)n-=x;
        for(;;n++){
            if(s.even()>=53&&n>=peak-1&&rnd()%7==0){
                if(pooled<int(pool.size()))pool[pooled++]=s.g;
                else pool[rnd()%pooled]=s.g;
            }
            if(s.even()>=53&&(n>peak||(n==peak&&s.h[4]<peakF))){
                peak=n;peakF=s.h[4];partial=s.g;
                cout<<trial<<' '<<n<<' '<<s.h[0]<<' '<<s.even()<<' '<<s.h[4]<<' ';
                for(auto b:s.g)cout<<int(b);cout<<'\n'<<flush;
            }
            if(n==683)break;
            array<vector<pair<int,int>>,8> possible;
            for(int e=0;e<1024;e++)if(!s.g[e]&&D[edgeA[e]]){
                int i=edgeA[e],x=edgeX[e],dir=1<<i,z=0,f=0,bill=0;bool ok=true;
                for(int q:onface[e]){
                    int d=faces[q].dim,v=s.occ[q];
                    if(d==2){z+=v==0;f+=v==3;}
                    else{if(v==faces[q].limit){ok=false;break;}if(v+1==faces[q].limit)bill+=d>4?1:3;}
                }
                if(!ok||s.h[0]-z<9 || (freez&&z))continue;
                for(int v:{x,x^dir}){
                    if(pc(s.deg[v])>=7){ok=false;break;}
                    for(int k=0;k<28;k++)if(!(stmask[k]&dir)){
                        int ld=pc(s.deg[v]&~stmask[k]),sum=s.sh[stslot[v][k]]+star(ld+1)-star(ld);
                        if(sum>632){ok=false;break;}
                        if(sum>=604)bill+=(sum-603)/5;
                    }
                    if(!ok)break;
                }
                if(ok)possible[i].push_back({70*f+shadow*bill+int(rnd()%noise),e});
            }
            int pick=-1,most=1000000;
            for(int i=0;i<8;i++)if(D[i]&&!possible[i].empty()){
                int tight=int(possible[i].size())*30/D[i]+rnd()%45;
                if(tight<most){most=tight;pick=i;}
            }
            if(pick<0)return;
            int e=min_element(possible[pick].begin(),possible[pick].end())->second;
            s.edge(e);D[pick]--;appended++;
        }
        if(n==683){legal683++;
            if(s.sx||s.ex||s.h[0]<9)abort();
            if(s.even()>=53 && s.h[4]<record){record=s.h[4];best=s.g;
            }
        }
    }
};
int main(int argc,char**argv){
    setup();Graph g{};for(auto& b:g){int v;if(!(cin>>v))return 1;b=v;}
    Growth search(stoul(argv[1]),g);
    for(int t=0;t<stoi(argv[2]);t++){search.trial(t);if(search.record==0)break;}
    cerr<<"peak "<<search.peak<<" complete "<<search.legal683<<" best "<<search.record<<"\n";
}

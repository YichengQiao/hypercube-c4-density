// At most one discrepancy from the default ranges.
    int flagged=-1;
    for(int j=0;j<n;j++)if(cnt[a[j]]==4)flagged=j;
    int nil=0;
    if(!idle){
      for(int i=0;i<n;i++){
        int e=a[i];
        for(int k=0;k<8;k++)if(k!=e%8&&!num[ix[e][k]]&&l.value((e/8)^(1<<k),e%8)==1){
           if(++nil>1 || (flagged!=-1 && flagged!=i))return false;
           flagged=i;
        }
      }
    }
    bool open=!idle&&flagged==-1;
    pair<int,int> range[256];for(auto& x:range)x={n==9?5:4,6};
    for(int i=0;i<n;i++){
       int e=a[i],k=cnt[e];for(int v:{e/8,endv(e)}){
          range[v]={k>=3?5:4,k<=1?4:5};
          if(flagged==i)range[v]=nil?pair{max(4,k+1),min(5,k+2)}:pair{5,6};
          if(!k)range[v]={3,4};
       }
    }
    // Non-ordinary sites change a sum bound by at most one.
    int flex=open||(idle&&n<9);
    for(int j=0;j<n+6;j++){
       int e=j<6?m[j]:a[j-6];
       int suml=0,sumr=0;
       for(int v:{e/8,endv(e)}){
          int yes=0,no=0,mi=-flex,ma=flex;
          for(int i=0;i<8;i++){
              int b=l.value(v,i);yes+=b==1;no+=b==0;
              auto [x,y]=range[v^(1<<i)];x-=5;y-=5;
              mi+=b==-1?min(x,-y):b?x:-y;
              ma+=b==-1?max(y,-x):b?y:-x;
          }
          auto [lo,hi]=range[v];
          lo=max(lo-flex,yes);hi=min(hi+flex,8-no);
          if(lo>hi||12-2*lo<mi||12-2*hi>ma)return false;
          suml+=lo;sumr+=hi;
       }
       if(j>=6){
          int val=cnt[e]+7;
          if(suml>val||sumr+(!idle&&(open||j==flagged+6))<val)return false;
       }
    }

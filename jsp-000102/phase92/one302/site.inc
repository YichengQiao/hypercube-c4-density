// Try to cover the edges of b outside g[id] by one site.
     for(int id=0;id<n;id++){
       if(popcount(b[0]&~g[id][0])>1 || seen[id])continue;
       int q=-1,x=-1;bool ok=true;
       for(int i=0;i<7;i++){
         U h=b[i]&~g[id][i];
         if(!h)continue;
         if(h&(h-1)){ok=false;break;}
         int y=countr_zero(h);
         q=i;x=y+(y>>i<<i);
       }
       if(!ok)continue;
       if(q<0){q=0;x=0;}
       for(int u:{x,x+(1<<q)}){
         bool covered=true;
         for(int i=0;i<7;i++)if(b[i]&~(g[id][i]|slot(u,i)))covered=false;
         if(!covered)continue;
         cout<<j<<' '<<id<<' '<<m<<' '<<t<<' '<<u<<'\n';
         seen[id]=true;break;
       }
     }
    }
   }
 }
}

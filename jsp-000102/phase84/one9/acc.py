"""Additional exact shortcuts for completely unpinned vertices."""
from geo import *
env={};exec((V/'acc.py').read_text(),env)
def table(s):
    s=env['table'](s)
    s=edit(s,'parent,sign{};','parent,sign{},active{};')
    s=edit(s,'parent[v]=u;', 'active[x]=active[x^(1<<j)]=1;parent[v]=u;')
    s=edit(s,'int yes=0,no=0;for(int i=0;i<8;i++){',
        """if(!l.active[x]){
                assert(plus[x]+minus[x]==0);row[x]={0,8,0,0,0};continue;}
                int yes=0,no=0;for(int i=0;i<8;i++){""")
    s=edit(s,'auto [lo,hi,u,g,h]=row[x];int li=9,ui=-1;',
        """auto [lo,hi,u,g,h]=row[x];int li=9,ui=-1;
                if(lo==0 && hi==8 && !plus[x] && !minus[x]){
                    int j=min({left-qU-opp,zmo-1-qG,K-qH[pc(x)%2]});
                    assert(0<=j&&j<=7);
                    row[x][0]=5-(j>=1)-(j>=3)-(j>=6);
                    row[x][1]=6+(j>=1)+(j>=3);
                    continue;
                }""")
    return s

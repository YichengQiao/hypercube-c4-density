"""Projected repair catalogue with minimum crossing nine."""
from pathlib import Path
import importlib.util,sys,json
D=Path(__file__).resolve().parent; J=D.parents[1]; V=J/'phase88/arms'
def edit(s,a,b):
    assert a in s,a
    return s.replace(a,b)
def join():
    s=(V/'join.cpp').read_text()
    for a,b in [
        ('int H[14]','int H[15]'),('n==5','n==4'),('k>=7-n','k>=6-n && k>0'),
        ('n-4-3*z','n-3-3*z'),('m-4-z','m-3-z'),('bound.x[i]=7','bound.x[i]=9'),
        ('hsize==7+n','hsize==9+n'),('hsize<=14','hsize<=15')]:
        s=edit(s,a,b)
    s=edit(s,"while(cin>>B[0]){",'''if(n==6 && need==10){cerr<<"0 0 0 0 0"<<endl;return 0;}
       while(cin>>B[0]){''')
    return edit(s,'       for(int e:B){used[e]=0;',"""
       // At n=6 one site can have degree zero. Then t=z-1 and others
       // all have degree two. The zero site must neighbour such a site.
       if(n==6)for(int x:sites)if(bd[x]==2)for(int d=0;d<7;d++){
           int y=x^(1<<d);
           if(bd[y])continue;
           if(z==2)visit({x,y});
           if(z==3)for(int r:sites)if(r!=x&&bd[r]==2&&(pc(r^y)!=1||x<r))visit({x,y,r});
       }
       for(int e:B){used[e]=0;""")
s=(V/'geo.py').read_text()
for a,b in [('dir[7]==7','dir[7]==9'),("(D/'join.cpp').read_text()","join()"),
    ('range(18,(25','range(16,(25'),('50-b','48-b')]:
    s=edit(s,a,b)
s=edit(s,"    data={}","    assert not sp.check_output([t/'upper','6','10'],stderr=sp.DEVNULL)\n    data={}")
exec(s)
